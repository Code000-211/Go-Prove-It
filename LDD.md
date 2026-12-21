# Lean-driven development in a Go project

Use `gpi` for small, deterministic decisions whose behavior you can state independently of the algorithm. It reads a Go source file and generates a theorem for every listed contract. Go code stays in the application. Lean runs during development or CI.

## 1. Install the checker

Install Go 1.22 or newer and [Elan](https://lean-lang.org/install/). The tested environment is Linux/amd64, Go 1.26.12 and Lean 4.37.1. Install once from any directory.

```sh
go install github.com/Code000-211/Go-Prove-It/cmd/gpi@latest
elan toolchain install leanprover/lean4:v4.37.1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
```

Put your Go binary directory and Elan's bin directory on PATH. With a standalone Lean installation, just make sure `lean --version` reports the tested version. For reproducible local use, replace `@latest` with the reviewed commit SHA.

The CLI does not require the cgo bridge, an import in your application, or changes to go.mod. Inside this repository you can use `go run ./cmd/gpi` in place of `gpi`.

## 2. State the behavior first

Here is a complete example for a fresh Go module. In an existing project, use your own function and run the commands from the module root.

```sh
go mod init example.org/quota
cat > quota.go <<'GO'
package quota

func Remaining(limit, used uint32) uint32 {
    panic("TODO")
}
GO
gpi init quota.go Remaining
```

The draft records the signature and leaves `expect` empty. Write the intended behavior in `gpi.json`. The amount available should reach zero when usage exceeds the limit.

```json
{
  "version": 1,
  "contracts": [
    {
      "file": "quota.go",
      "package": "quota",
      "signature": "Remaining(limit, used uint32) uint32",
      "expect": "limit - used"
    }
  ]
}
```

Here subtraction in the specification is subtraction on natural numbers with a floor of zero. In Go, unsigned subtraction wraps. This difference is deliberate.

## 3. Let an agent implement and check

Run `gpi check -json`. An explicit call to `panic` is unsupported. Replacing it with `return limit - used` should produce a confirmed counterexample. One failing pair is limit 0 and used 1, for which Go returns 4294967295. Give the agent the reported inputs, ask it to turn them into a Go regression test, and keep the contract fixed.

A correct implementation handles exhausted capacity first.

```go
func Remaining(limit, used uint32) uint32 {
    if used >= limit {
        return 0
    }
    return limit - used
}
```

```sh
gpi check
go test ./...
gpi lean > Contracts.lean
lean -DwarningAsError=true Contracts.lean
```

The last two commands are optional. They let you inspect and replay the proof. Regenerate it after any edit. `gpi add path/file.go Function` appends a blank contract for another function. See [the four contracts](gpi.json) and [quota examples](examples/quota/quota.go).

## What the agent sees

| Status | Meaning | Next action |
| --- | --- | --- |
| `proved` | Lean checked the modeled implementation over the declared domain, including any `max` bounds | Run tests for integration and uncovered behavior |
| `counterexample` | Lean confirmed specific inputs, a wrong result, a reachable panic or nontermination | Reproduce in Go with a timeout for suspected cycles, add a regression test and fix the implementation |
| `unproved` | Timeout, missing Lean, or the tactics could not establish the theorem | Inspect the theorem and diagnostic. Keep the check failing |
| `unsupported` | The target, signature, types, syntax or expectation could not be modeled | Correct the target or isolate a smaller pure function |

`gpi check` returns 0 only when every contract passes, 1 for failed obligations and 2 for a configuration or invocation error. Use `-json` for a report with `spec_sha256`, `results` and an optional `error`. The result includes a source hash when translation succeeds. Witness values are strings to preserve uint64 precision. The default `-timeout 20s` applies separately to the initial proof and any witness confirmation. Paths in a custom `-spec FILE` are relative to the working directory.

For eligible loops, `gpi check` automatically [searches for invariants and termination measures](ADVANCED.md#automatic-proof-search) when the first proof fails without a counterexample. Up to four retries share one additional timeout interval per contract. The checker keeps `gpi.json`, any explicit hints and the approved digest intact. A successful retry includes `search.loops` in the JSON report. Use `search.attempts` to track the number of retries.

For a remaining `unproved` result, inspect `detail` and the generated theorem. Use `-search 8` to allow more candidates or `-search 0` to inspect the first attempt. Use the same options for `gpi lean` to reproduce the selected proof. A failed search is still a failed check. Keep any change to reviewed contracts on a separate review path.

## Protect the approved behavior

A proof cannot tell whether an agent weakened the intended requirements. Review the contracts separately. Keep the accepted digest in a repository variable such as `GPI_SPEC_SHA256` that implementation agents cannot edit. Compute it from the approved version with `sha256sum gpi.json`. In CI never recompute the expected digest from the proposed changes.

For local or other CI systems run `gpi check -sha256 "$GPI_SPEC_SHA256" -json`. Alternatively, `gpi check -spec /trusted/gpi.json` checks the current working tree against a separately managed contract file.

For GitHub Actions, copy this job into a workflow in the consuming repository. Replace `REVIEWED_COMMIT_SHA` with the full commit hash of a reviewed Go Prove It revision. The action installs the pinned Lean release with checksum verification, builds the CLI from the action's own checkout and checks the caller's contracts.

```yaml
name: Contracts
on: [pull_request, push]
permissions:
  contents: read
jobs:
  contracts:
    runs-on: ubuntu-24.04
    timeout-minutes: 15
    steps:
      - uses: actions/checkout@v4
        with:
          persist-credentials: false
      - uses: actions/setup-go@v5
        with:
          go-version: '1.26.x'
          cache: false
      - uses: Code000-211/Go-Prove-It@REVIEWED_COMMIT_SHA
        with:
          spec-sha256: ${{ vars.GPI_SPEC_SHA256 }}
      - run: go test ./...
```

Require this check before merging. Protect workflow edits, the verifier revision and contract changes with independent review. An agent with permission to change these controls or bypass the merge rules can bypass the policy. For intentional API changes, agree on the new contract, review its diff, then update the trusted digest. Copy the [agent instructions](AGENTS.md) into your project's instructions as appropriate.

## Supported language and trust boundary

* Target a named, non-generic top-level function in a local active Go file. It must type-check in isolation with up to 32 named parameters and one unnamed result. The scalar types are `bool`, `uint8`, `uint16`, `uint32` and `uint64`.
* Write pure expressions, single-variable `:=` or `var` bindings, early-return guards or fully returning `if/else` branches. Comparisons, Boolean operators, addition, subtraction, multiplication, division and remainder by a positive constant, and two-argument built-in `min` and `max` are supported. Each expression is limited to 256 nodes after expansion.
* Expectations use Go operator precedence and can include products of variables such as `rows * columns`. Numbers are unbounded naturals, decimal literals have up to 78 digits, subtraction saturates at zero and `choose(condition, a, b)` selects a branch. Reference only parameters. The expected output must match the Boolean or numeric result kind.
* Go intermediate arithmetic wraps at the actual word width. Inputs are modeled as bounded natural numbers, with Booleans encoded as 0 or 1. The proof compares the two outputs for every representable input within the contract bounds. When proof search fails, the checker tries solver suggestions and up to 512 total candidate tuples. Only a separate kernel check of a concrete disagreement earns `counterexample`. A search can miss a witness.
* See [advanced contracts](ADVANCED.md) for loops, recursion, slices, maps, structs and goroutines. The [example contract file](examples/advanced/gpi.json) shows `max` for inclusive bounds, `fields` for named struct inputs and guarded lookups. The [induction examples](examples/induction/gpi.json) use a single base case and step for supported traversals and recursive functions. The [nested loop examples](examples/nested/gpi.json) use [automatic invariant inference](ADVANCED.md#automatic-invariants-for-nested-loops) for each level, including cases with several accumulators. The [loop exit and arithmetic guide](ADVANCED.md#loop-exits-and-nonlinear-updates) covers `break`, `continue`, early `return`, first matches, powers and polynomial sums. The [general control flow guide](ADVANCED.md#while-loops-labels-and-goto) explains jumps, while loops, termination and optional `loops` hints. Use a [reference recurrence](ADVANCED.md#nonlinear-recurrences) for mutually dependent nonlinear state. There is no iteration cap. An optional `max` restricts the input domain and remains visible even when the proof model is `induction`. Keep it fixed during implementation. A fork/join proof assumes worker progress.
* The Go parser, type checker, file selection and translation to Lean are trusted. The exported theorem concerns this translation. Compare it with the original [exact-source experiment](VERIFICATION.md), which separately checks reconstruction of one fixed Go file. Neither approach verifies the Go compiler, binaries or runtime.
* Use the default build context. Custom tags, overlays, test files, cgo targets, shared mutable state, arbitrary helper calls, pointers, floats, general concurrency and I/O are outside this verifier. Run Go tests, fuzzing and race checks for the rest. Unlisted functions and missing business requirements are never inferred from a green report.
