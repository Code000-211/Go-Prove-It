# Go Prove It

[![Verify Lean and Go](https://github.com/Code000-211/Go-Prove-It/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/Code000-211/Go-Prove-It/actions/workflows/ci.yml)

**Lean-driven development for Go.** Write a contract in JSON. The `gpi` CLI reads the Go function body, translates it into Lean 4 and asks Lean to prove that the implementation satisfies the contract for every input in the declared domain.

Lean runs during development or CI, so the checker adds no dependencies to your application. To call Lean functions from Go at runtime, use the [separate cgo bridge](#run-the-lean-to-go-bridge-and-original-demo).

[Quickstart](#check-your-own-go-project) · [Automatic proof search](#automatic-proof-search) · [Agents and CI](#agents-and-ci) · [Supported Go](#supported-go) · [Verification guide](VERIFICATION.md)

## Check your own Go project

Install Go 1.22 or newer and [Lean 4.37.1](https://lean-lang.org/install/). Make sure `lean` is available on `PATH` and add your Go binary directory if needed.

```sh
go install github.com/Code000-211/Go-Prove-It/cmd/gpi@latest
lean --version
```

### 1. Describe the intended behavior

Suppose a quota should have zero capacity left when usage exceeds the limit. Start with a small Go module and an implementation that misses this edge case.

```sh
mkdir quota-demo && cd quota-demo
go mod init example.org/quota
cat > quota.go <<'GO'
package quota

func Remaining(limit, used uint32) uint32 {
	return limit - used
}
GO
gpi init quota.go Remaining
```

`gpi init` records the signature in `gpi.json`. To [complete the contract](LDD.md#2-state-the-behavior-first), replace `"expect": ""` with `"expect": "limit - used"`.

### 2. Reproduce the counterexample

Run `gpi check` to see which inputs break the contract.

```text
counterexample  quota.go:3  Remaining(limit, used uint32) uint32
  inputs map[limit:0 used:1], got 4294967295, expected 0
```

Contract arithmetic uses natural numbers, so `0 - 1` stops at zero. Go subtracts at the declared word width, so `uint32` wraps to 4294967295. Lean confirms the mismatch on those inputs.

### 3. Fix the function and replay the proof

Keep the contract unchanged. Replace the function in `quota.go` with the [guarded implementation](examples/quota/quota.go).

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
gpi lean > Contracts.lean
lean -DwarningAsError=true Contracts.lean
```

`gpi check` now reports `proved` for all 2⁶⁴ pairs of `uint32` inputs. The last two commands export the theorem and replay it directly in Lean. In an existing module, run `gpi init FILE.go FUNCTION` from the module root, then use `gpi add FILE.go FUNCTION` for additional functions.

## Automatic proof search

How do you prove a loop terminates when a counter sometimes **increases**? In [`Refill`](examples/search/search.go), each iteration either consumes one item or spends one reserve unit to reset the item count to 17.

```go
for reserve != 0 || left != 0 {
	if left > 0 {
		left--
	} else {
		reserve--
		left = 17
	}
}
```

`gpi` discovers the **termination measure** `18 * reserve + left`. Consuming an item lowers it by one. Refilling subtracts 18 and adds 17, so it also lowers the measure by one.

The checker also searches for **invariants**, statements that stay true at the start of every iteration. In [`Batches`](examples/search/search.go), subtracting seven items and counting one more batch preserves `n + 7 * count == old(n)`, where `old(n)` is the original input.

When an eligible loop proof fails without a counterexample, `gpi` uses short execution traces to propose invariants and measures. Lean checks the initial state, every continuing branch, strict decrease and the result on every exit. **The proof has no iteration cap.** If the search cannot establish the theorem, the result stays `unproved`.

Run the [seven contracts without manual hints](examples/search/gpi.json) from the root of this repository.

```sh
go run ./cmd/gpi check -spec examples/search/gpi.json -json
```

The [search](ADVANCED.md#automatic-proof-search) defaults to four retries per contract. Use `-search 0` to see the first attempt alone or `-search 8` for the maximum budget. All retries share one additional `-timeout` interval, 20 seconds by default. Use the same settings with `gpi lean` to export the selected proof.

## Agents and CI

Review `gpi.json` before an agent edits the implementation. Store the approved file's SHA-256 digest in a protected CI variable called `GPI_SPEC_SHA256` and pin the checker revision. Run the contract check and your Go tests from the project root.

```sh
gpi check -json -sha256 "$GPI_SPEC_SHA256"
go test ./...
```

| Status | What to do next |
| --- | --- |
| `proved` | Review the proof scope. A successful retry includes the checked invariants and measures in `search.loops`. |
| `counterexample` | Turn the Lean-confirmed input into a regression test. Check for a wrong result, panic or nontermination. |
| `unproved` | Inspect `detail` and the exported theorem. Try more candidates or supply [loop hints](ADVANCED.md#supplying-proof-hints). |
| `unsupported` | Check the signature, contract and Go constructs against the [supported patterns](ADVANCED.md). |

Only `proved` passes. The checker leaves the reviewed contract intact. Explicit loop hints must also pass Lean's checks.

[Lean-driven development guide](LDD.md) · [CI setup](LDD.md#protect-the-approved-behavior) · [GitHub Action](action.yml) · [Agent instructions](AGENTS.md) · [Example contracts](gpi.json)

## Supported Go

Start with a pure, named function that type-checks in isolation. Scalar inputs and results can use `bool`, `uint8`, `uint16`, `uint32` and `uint64`. An optional `max` narrows the proof to the declared input bounds.

| Examples | What Lean checks |
| --- | --- |
| [Collections, structs and goroutines](examples/advanced/gpi.json) | Read-only slices and maps, flat structs and independent workers that each send one result, assuming worker progress |
| [Loops and recursion](examples/induction/gpi.json) | Base cases and inductive steps for supported traversals and recursive functions |
| [Nested loops](examples/nested/gpi.json) | Relationships between inner and outer counters and accumulators |
| [Loop exits](examples/control/gpi.json) | `break`, `continue`, early returns, first matches and nonlinear updates |
| [General control flow](examples/flow/gpi.json) | While-style loops, labels, `goto`, termination and [nonlinear recurrences](ADVANCED.md#nonlinear-recurrences) |

**Proof scope.** Lean checks the translated function against the stated contract. The Go parser, type checker and translator are trusted. Unlisted code, missing requirements, the compiler and the runtime remain outside the proof. Use Go tests, fuzzing and race checks for integration and concurrent behavior. See the [language and trust boundary](LDD.md#supported-language-and-trust-boundary).

## Run the Lean-to-Go bridge and original demo

The bridge generates typed Go wrappers and calls Lean in the same process. The [demo](cmd/demo/main.go) runs a Lean range check and a native Go implementation on the same inputs.

Use Linux with Go 1.22 or newer, GCC, cgo enabled and [Elan](https://lean-lang.org/install/). The [toolchain file](lean-toolchain) selects Lean 4.37.1. The tested platform is Linux/amd64 with Go 1.26.12.

Clone the repository and run

```sh
git clone https://github.com/Code000-211/Go-Prove-It.git
cd Go-Prove-It
go generate ./...
go run ./cmd/demo
```

`go generate ./...` checks the proofs and builds the bindings. Run it again after changing the Lean sources, the Go range check or the toolchain. Go does not automatically run generators during a build.

### Why prove a range check?

A buffer has 100 bytes. A caller requests four bytes at offset `MaxUint64 - 1`. The usual check `offset + count <= size` accepts this request because the sum wraps to 2.

The [Go implementation](bounds/bounds.go) checks the offset before subtracting.

```go
func InBounds(offset, count, size uint64) bool {
	return offset <= size && count <= size-offset
}
```

Run `sh verify.sh` to check the contracts, replay the exported theorems and run the [exact-source experiment](VERIFICATION.md). Lean checks the reconstruction of `bounds/bounds.go` and proves the range check. The script then removes the overflow guard in a temporary copy. Lean proves a counterexample and Go runs the faulty code on that input.

### Use the bridge

```go
package main

import (
	"fmt"

	lean "github.com/Code000-211/Go-Prove-It"
	"github.com/Code000-211/Go-Prove-It/bounds"
)

func main() {
	fmt.Println(lean.Remaining(100, 70))      // 30
	fmt.Println(lean.Take("Go🐹 and Lean", 3)) // Go🐹
	fmt.Println(lean.InBounds(70, 30, 100))   // true via cgo
	fmt.Println(bounds.InBounds(70, 30, 100)) // true in native Go
}
```

The `bounds` subpackage builds with cgo disabled. The root package needs generated files. To use it in another module, generate the bindings in a local checkout first. Import the package as above and run these commands from the consuming module, adjusting the checkout path as needed.

```sh
go mod edit -require=github.com/Code000-211/Go-Prove-It@v0.0.0 -replace=github.com/Code000-211/Go-Prove-It=../Go-Prove-It
go mod tidy
```

### Export another Lean function

Add a definition before `end LeanGo` in [LeanGo.lean](LeanGo.lean).

```lean
@[export lg_IsEven]
def isEven (n : UInt64) : Bool := n % 2 == 0
```

Run `go generate ./...` and call `lean.IsEven(42)`. Start the Go name after `lg_` with a capital letter. Use valid Go parameter names. Adding an export creates a binding. Write a theorem separately for each property you want to prove.

| Lean | Go |
| --- | --- |
| `Bool` | `bool` |
| `UInt8`, `UInt16`, `UInt32`, `UInt64` | `uint8`, `uint16`, `uint32`, `uint64` |
| `String` | `string` |

The [generator](internal/Generate.lean) handles pure functions with one or more arguments and one result. Strings are copied, embedded NUL bytes survive, and invalid UTF-8 is replaced. `Take` counts Unicode code points. The runtime serializes calls on one OS thread. For small operations, consider batching work inside Lean.

## Project information

[Contributing](CONTRIBUTING.md) · [Security](SECURITY.md) · [Verification](VERIFICATION.md)

Go Prove It is licensed under the [GNU General Public License version 3 only](LICENSE) (GPL-3.0-only). Third-party toolchains and libraries retain their own licenses. Review their redistribution requirements before shipping linked binaries.
