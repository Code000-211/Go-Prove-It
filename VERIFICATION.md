# Does Lean check the implementation?

This page documents the original exact-source experiment. For the reusable command that checks functions in other projects, see [Lean-driven development](LDD.md).

Here we check one small Go function under an explicit model of Go arithmetic. The project has two independently written implementations of the same range check.

* [`lean.InBounds`](LeanGo.lean) calls the executable Lean definition through cgo. The theorem `inBounds_iff` refers directly to that definition.
* [`bounds.InBounds`](bounds/bounds.go) runs entirely in Go. Lean reads the source file during verification. You can use this package without cgo after checking it.

## Reproduce the experiment

Use Linux with a C compiler, cgo, Go 1.22 or later, and the Lean version in `lean-toolchain`. The tested versions were Go 1.26.12 and Lean 4.37.1 on Linux/amd64. From the project root run

```sh
sh verify.sh
```

The script checks [gpi.json](gpi.json), the [advanced contracts](examples/advanced/gpi.json), the [induction contracts](examples/induction/gpi.json), the [nested loop contracts](examples/nested/gpi.json), the [loop exit contracts](examples/control/gpi.json), the [control flow contracts](examples/flow/gpi.json) and the [proof search contracts](examples/search/gpi.json). It replays all six example proof files, generates the bridge, checks the proofs, tests the compiled implementations, and checks two temporary variants under `.build/`. Your Go source stays unchanged.

| Go expression after `return` | Result |
| --- | --- |
| `offset <= size && count <= size-offset` | Proved for all inputs |
| `offset <= offset+count && offset+count <= size` | Proved for all inputs |
| `offset+count <= size` | Refuted by a concrete counterexample |

For the third version, set both `offset` and `size` to `18446744073709551615`, and `count` to `1`. The sum is mathematically 2⁶⁴. Go's unsigned addition wraps to zero, so the faulty code returns true. The required answer is false.

A failed proof can also mean the tactic needs help. The script therefore asks Lean to [prove that this input breaks the modified implementation](proof/testdata/Counterexample.lean). Then it [runs the compiled faulty Go function](proof/testdata/witness_test.go) and compares the answer to the Lean function via cgo.

## How the proof refers to the Go file

1. [GoSource.lean](proof/GoSource.lean) reads the entire file with `include_str`. A small parser turns the return expression into a typed syntax tree. The kernel checks `exact_source` by reconstructing the file from that tree and comparing it to the included text. This catches a parser that silently drops a guard or swaps operands.
2. The evaluator gives `+` and `-` the wrapping behavior of `UInt64`. The independent specification uses arbitrary-precision natural numbers. It requires the mathematical sum of offset and count to be at most size.
3. [Correct.lean](proof/Correct.lean) proves `correct` for all three inputs. Its theorem `verified` ties the exact source check to agreement with the executable Lean implementation on all 2¹⁹² input triples. Lean checks the arithmetic proof symbolically.
4. [Go tests](lean_test.go) exercise the compiled Go and Lean implementations on boundary cases and 4,096 deterministic inputs. The tests use `bits.Add64` to check the carry independently.

## Scope and trust

The parser supports the fixed signature and file shape in `bounds/bounds.go`. It accepts a single comparison or two comparisons joined by `&&`. Comparisons use `<` or `<=`. Each operand is a parameter or a single sum or difference of two parameters. Changes in whitespace, comments, or unsupported syntax can make verification stop even when the code is correct.

The proof relies on the correspondence between this small evaluator, its source renderer and Go semantics, including the standard meanings of `uint64` and `bool`. It also relies on the build reading the same file. Compiler correctness, machine code, the cgo interface, and other Go functions are outside the proof.

For routine checks run `go generate ./... && go test ./...`. The generation step rebuilds the proof from the current file. Running `go test` alone exercises the compiled code and skips the proof step.


## Implementation checks in the reusable CLI

The [CLI](LDD.md) uses a separate Go parser and type checker. Its trusted translator matches the selected implementation to a typed expression, a symbolic recurrence or a specialized induction pattern. Lean checks the resulting value equation and the required indexing conditions. The [supported patterns](ADVANCED.md) describe the precise restrictions, including the progress assumption for independent goroutines.

For a concrete regression, `FirstOrZero` in [advanced.go](examples/advanced/advanced.go) satisfies `choose(len(xs) > 0, xs[0], 0)`. Removing the empty-slice guard produces a kernel-confirmed indexing panic at length zero. The [safety tests](internal/ldd/constraints_test.go) check this panic and also verify that a counterexample outside a declared maximum is rejected. Run the tests without modifying the example files.

```sh
go test -count=1 ./internal/ldd -run 'TestLeanConstraints|TestWitnessRespectsAssumptions|TestAdvancedContracts'
```

## Induction regression checks

The [recurrence tests](internal/ldd/recurrence_test.go) compare generated theorem text for bounds of 17 and 1,000,000. Only the domain hypothesis changes in the counting example. The suite also checks a fixed loop at the maximum `uint64` count, an incorrect update after step 17 and an overflow in both recursive and iterative doubling. Each reported counterexample requires a separate Lean theorem.

The [invariant tests](internal/ldd/invariant_test.go) compare the nested interpreter with compiled Go, replay proofs for multiple loop shapes and check rejection of unstable bounds. Deliberate errors include skipping column 17, overflowing an eight-bit counter and indexing an empty slice in a loop with an unused result. A constant result with an unsolved inner recurrence stays `unproved` with search disabled. The fallback proves it by induction on a decreasing rank over the translated control flow.

The [control flow tests](internal/ldd/control_test.go) compare 252 executions of a nested loop with compiled Go. The cases combine all three jumps, wraparound and empty ranges. Lean also checks that skipped reads need no bounds proof on unreachable paths, and confirms counterexamples for reachable unsafe reads, incorrect exits, a reversed membership test and nonlinear overflow.

```sh
go test -count=1 ./internal/ldd -run 'TestRecurrence|TestNested|TestInferred|TestControl'
```

The [general control flow tests](internal/ldd/flow_test.go) compare 252 combinations of nested jumps and a backward `goto` with compiled Go. The proof tests cover successful termination, incorrect invariants and measures, unsafe reads, division by zero, an incorrect reference recurrence, and cycles with periods of one and 256 transitions. A diagnostic cutoff cannot establish a cycle. The [flow examples](examples/flow/flow_test.go) also compare fifth powers and repeated squaring with Go's `math/big` arithmetic.

The [proof search tests](internal/ldd/proof_search_test.go) check that symbolic slices, input limits, the theorem statement and explicit proof hints survive retries. A loop stalls at 213 even though the sampled prefixes all decrease. Lean rejects the proposed proof and independently confirms the cycle. The [external module test](cmd/gpi/integration_test.go) exercises a rejected candidate followed by a successful retry and verifies that the approved contract file is byte-for-byte unchanged.
