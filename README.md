# Go Prove It

Specify what a Go function should do, then use Lean 4 to check whether the implementation meets that contract for every input in the declared domain.

## Check your own Go project

Install Go 1.22 or newer and [Lean 4.37.1](https://lean-lang.org/install/). From your Go module root, replace the example file and function with yours.

```sh
go install github.com/Code000-211/Go-Prove-It/cmd/gpi@latest
gpi init quota.go Remaining
```

Set `expect` in the generated `gpi.json`. This [example](examples/quota/quota.go) requires remaining capacity to stop at zero.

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

Run `gpi check` or `gpi check -json` for an agent. The checker models Go arithmetic at the declared word width. Specifications use natural numbers. With a naive subtraction, a limit of 0 and usage of 1 would produce 4294967295 in Go instead of the required 0.

The CLI reads the Go implementation and generates Lean proof obligations. It supports unsigned integers, Booleans, local bindings, conditional returns, selected loops and recursion, read-only slices and maps, flat structs and independent goroutines that each send one result. It requires no application dependencies or cgo.

Try the [advanced examples](examples/advanced/advanced.go), [induction examples](examples/induction/induction.go), [nested loops](examples/nested/nested.go), [loop exits](examples/control/control.go), [general control flow](examples/flow/flow.go) and [proof search](examples/search/gpi.json) from the repository root.

```sh
go run ./cmd/gpi check -spec examples/advanced/gpi.json
go run ./cmd/gpi check -spec examples/induction/gpi.json
go run ./cmd/gpi check -spec examples/nested/gpi.json
go run ./cmd/gpi check -spec examples/control/gpi.json
go run ./cmd/gpi check -spec examples/flow/gpi.json
go run ./cmd/gpi check -spec examples/search/gpi.json -json
```

Lean checks supported loops and recursive calls by induction, with no iteration cap. The checker reads the actual Go body and generates a base case and a step. For example, `Wide` and `WideRec` prove `2*n` for every `uint32` input using a `uint64` result. An optional `max` restricts the contract's input domain.

For [nested loops](ADVANCED.md#automatic-invariants-for-nested-loops), the checker infers what each inner loop adds and proves that result before using it in the outer induction. In `RunningTotal`, a counter increases at every cell and its new value feeds a second accumulator. Lean proves `wrap32(triangle(rows * columns))` for all pairs of `uint32` dimensions.

The [loop exit examples](ADVANCED.md#loop-exits-and-nonlinear-updates) cover `break`, `continue` and early `return`, including a return from a nested loop. A first-match search can use `contains(xs, key)` or `indexOf(xs, key)`. For nonlinear updates, the checker handles products of counters, sums of squares and cubes, powers and factorials.

For [while loops, labels and `goto`](ADVANCED.md#while-loops-labels-and-goto), Lean also proves termination. A repeated active state can yield a checked nontermination counterexample. The [nonlinear examples](ADVANCED.md#nonlinear-recurrences) include fifth powers, repeated squaring and two mutually dependent values.

When a loop proof fails without a counterexample, the CLI automatically [searches for invariants and decreasing measures](ADVANCED.md#automatic-proof-search). For example, it discovers that `18 * reserve + left` decreases even when `Refill` resets `left` to 17. Lean checks every branch before the CLI reports `proved`. Run `gpi check -json` to inspect successful proposals in `search.loops`. Explicit hints remain proof obligations.

Both slice sums are proved for arbitrary lengths. The goroutine example checks the returned value assuming worker progress. See [supported patterns and proof limits](ADVANCED.md) before choosing a contract. The translator and compilers are trusted. A successful check covers only the listed contracts.

**[Lean-driven development guide](LDD.md)** · [Agent instructions](AGENTS.md) · [Example contracts](gpi.json) · [GitHub Action](action.yml)

## Run the Lean-to-Go bridge and original demo

The separate bridge generates typed wrappers that call Lean in process. The original range-check example also checks reconstruction of one exact source file.

Use Linux with Go 1.22 or newer, GCC, cgo enabled and [Elan](https://lean-lang.org/install/). The [toolchain file](lean-toolchain) selects Lean 4.37.1. The tested platform is Linux/amd64 with Go 1.26.12.

Clone the repository and run

```sh
git clone https://github.com/Code000-211/Go-Prove-It.git
cd Go-Prove-It
go generate ./...
go run ./cmd/demo
```

`go generate ./...` checks the proofs and builds the bindings. Run it again after changing the Lean sources, the Go range check or the toolchain. Go does not automatically run generators during a build.

## Why prove a range check?

A buffer has 100 bytes. A caller requests four bytes at offset `MaxUint64 - 1`. The usual check `offset + count <= size` accepts this request because the sum wraps to 2.

The [Go implementation](bounds/bounds.go) checks the offset before subtracting.

```go
func InBounds(offset, count, size uint64) bool {
	return offset <= size && count <= size-offset
}
```

Run the experiment with

```sh
sh verify.sh
```

Lean proves the original and a second correct implementation. The script then removes the overflow guard in a temporary copy. Lean proves a counterexample and Go runs the faulty code on that input. A passing run ends with the faulty version returning true and the Lean version returning false.

The [original verification guide](VERIFICATION.md) describes the small Go grammar, the arithmetic model, and the trust boundary. The proof covers this function under that model. Other Go code, the compilers and the cgo interface remain outside the proof.

## Use the bridge

The [demo](cmd/demo/main.go) calls both implementations.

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

The `bounds` subpackage builds independently with cgo disabled. The root package needs locally generated files. For use in another Go module, generate the bindings in a local checkout, import the package as above and run these commands from the consuming module with the checkout path adjusted as needed.

```sh
go mod edit -require=github.com/Code000-211/Go-Prove-It@v0.0.0 -replace=github.com/Code000-211/Go-Prove-It=../Go-Prove-It
go mod tidy
```

## Export another Lean function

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
