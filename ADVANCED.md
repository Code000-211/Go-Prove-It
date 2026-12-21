# Checking loops, recursion, collections and goroutines

The [eight examples](examples/advanced/advanced.go) have [reviewable contracts](examples/advanced/gpi.json) and [ordinary Go tests](examples/advanced/advanced_test.go). From the repository root, run

```sh
go run ./cmd/gpi check -spec examples/advanced/gpi.json -json
go run ./cmd/gpi lean -spec examples/advanced/gpi.json > Advanced.lean
lean -DwarningAsError=true Advanced.lean
go test -race ./examples/advanced
```

| Example | What Lean checks | Scope |
| --- | --- | --- |
| `Sum`, `SumRec` | Both implementations return the mathematical sum modulo 2³² | Every finite list, by induction |
| `Double`, `DoubleRec` | The return value equals twice the argument | Every `n` from 0 through 4, inclusive |
| `FirstOrZero` | The index is safe and the correct value is returned | All slice lengths, including zero |
| `Lookup` | The fallback is used exactly when the key is absent | All read-only maps, including nil |
| `Contains` | The enabled window contains the position under half-open interval rules | All values of the declared fields and position |
| `ParallelMax` | The two worker results combine to give the maximum | All four inputs, assuming worker progress |

## Pick a proof scope

### Induction over the whole input

For example, the following function matches `"expect": "wrap32(sum(xs))"`.

```go
func Sum(xs []uint32) uint32 {
    var s uint32
    for _, x := range xs {
        s += x
    }
    return s
}
```

The checker matches the entire typed function and the expectation. It verifies the accumulator, traversal, element access, update and return. The generated theorem proves that a left fold with word-sized addition equals the mathematical sum reduced once at the end. The recursive version uses a right fold. Editing the increment or returning a different variable prevents that proof from being reused.

The following patterns use one input and one result of the same word width, or a slice of that word type. Replace `32` with `8`, `16`, `32` or `64` to match the type. Omit `max` for induction.

| Expectation | Loop with a zero-initialized accumulator | Recursive return after a zero or empty base case returning 0 |
| --- | --- | --- |
| `wrap32(sum(xs))` | `for _, x := range xs { s += x }` | `xs[0] + F(xs[1:])` |
| `n` | `for n > 0 { s++; n-- }` | `1 + F(n-1)` |
| `wrap32(triangle(n))` | `for n > 0 { s += n; n-- }` | `n + F(n-1)` |

The triangle function denotes `n * (n + 1) / 2` in natural numbers. The slice sum also accepts `for i := range xs` and `for i := 0; i < len(xs); i++` with `s += xs[i]`. The scalar countdown also accepts `n != 0` and a decrement in the post clause. The checker recognizes these shapes syntactically. It does not infer general loop invariants.

### Explicit bounds

For other supported loops or recursion, use an inclusive `max` on an unsigned parameter or a slice length. An example entry in the contract array is

```json
{
  "file": "examples/advanced/advanced.go",
  "package": "advanced",
  "signature": "DoubleRec(n uint32) uint32",
  "expect": "2 * n",
  "max": {"n": 4}
}
```

The theorem includes the hypothesis `n ≤ 4`. Lean checks **every** input satisfying that hypothesis. Callers must establish it. The CLI reports `max` in text and JSON, and labels bounded proofs with `model` set to `bounded`. Treat adding or lowering a maximum as a contract change. An agent should never insert one to get a passing result.

* Counted loops start at zero, compare with `<` and increment by one. The limit can be a constant, an unsigned input or `len(xs)`. Range loops can iterate over a slice or a nonnegative integer. Constant limits need no contract bound.
* Loops can update existing scalar accumulators using `=`, `+=`, `-=`, `++` or `--` and simple `if` guards. The counter and loop limit must remain stable apart from the counter's post-increment. Nested loops, `break`, `continue` and early returns in the loop are unsupported.
* Bounded recursion uses scalar parameters, begins with `if n == 0 { return base }` and ends with a return expression containing one direct call to `F(n-1, ...)`. The first parameter must be unsigned. Other arguments must be passed through unchanged.
* Unrolling supports up to 16 iterations or recursive steps. The expanded expression limit of 256 nodes also applies. Unsupported shapes, absent required bounds and excessive expansions fail the check. A zero bound still requires valid syntax.

## Read-only inputs

**Slices.** Use `[]bool` or an unsigned word slice. Both Go and the contract may use `len(xs)`, `xs[0]`, `xs[i]` and `xs[len(xs)-1]`. Indices can be nonnegative decimal literals, unsigned variables, loop indices, or the same slice's length minus a decimal literal. For a narrow unsigned index, the Go guard `int(i) < len(xs)` is supported when the conversion is lossless. For a bounded numeric slice, `sum(xs)` denotes the unwrapped sum. Use `wrap8`, `wrap16`, `wrap32` or `wrap64` when wraparound is intended.

The expectation `choose(len(xs) > 0, xs[0], 0)` is defined at every length. A bare `xs[0]` is undefined on empty slices. Safety checks follow branch conditions, short-circuit evaluation and loop guards. Lean must prove the checks as part of the goal. A confirmed invalid index in the implementation can yield `got: "panic"`. A confirmed invalid index in the specification yields `unsupported`. Nil and empty slices are indistinguishable in these operations.

**Maps.** Keys and values can each be a Boolean or unsigned word. Use `m[k]` or `value, ok := m[k]` in Go. In a contract, `choose(has(m, k), m[k], fallback)` preserves a present zero. The key must be a matching scalar parameter, an in-range decimal literal or a Boolean literal. A missing key yields the zero value and a false presence flag, including in a nil map.

**Structs.** Pass a flat struct by value and select fields directly, as in `w.Enabled && w.Start <= position && position < w.End`. Fields must be named scalars. Anonymous structs are recorded in the signature. For a local named type, `gpi init` and `gpi add` also record an ordered `fields` array such as `["Window.Enabled bool", "Window.Start uint32", "Window.End uint32"]`. The checker rejects changes to that list even if the function signature still matches. Pointers, embedding, nested fields, methods, aliases and generic types are outside this model.

The model assumes stable inputs throughout the call. It observes only the elements and keys that the two expressions read. Equal indices or keys must agree. Counterexamples use these observations, with labels such as `len(xs)`, `xs[0]`, `m[k].present`, `m[k].value` and `w.Start`. An observation outside a slice's length is irrelevant to its contents. There are at most 32 symbolic inputs, including fields, lengths, observed elements and two values per observed map key. General subslicing, writes, appends, map iteration and concurrent mutation are unsupported.

## Goroutines and channels

```go
func ParallelMax(a, b, c, d uint32) uint32 {
    left := make(chan uint32)
    right := make(chan uint32, 1)
    go func() { left <- max(a, b) }()
    go func() { right <- max(c, d) }()
    return max(<-left, <-right)
}
```

Use `"expect": "max(max(a, b), max(c, d))"`. The CLI labels this proof `fork-join`. The parent has straight-line code and immutable scalar bindings. Each anonymous worker sends one pure scalar result on a fresh channel of capacity zero or one. It can capture immutable scalars or take explicit scalar variable arguments. The parent must receive each result exactly once and unconditionally after the worker starts.

The translator checks this structure and substitutes each send expression for its matching receive. Lean proves the resulting value equation. This assumes runnable goroutines make progress and sufficient runtime resources exist. Scheduler fairness, arbitrary deadlocks and race freedom are outside the theorem. Shared mutation, worker dependencies, conditional receives, multiple sends, `select`, channel closing and locks are unsupported. Continue to run the Go race detector.

## Reading a result

The Go parser, type checker, pattern matching, lowering to Lean and correspondence between each accepted Go shape and its mathematical model are trusted. Proofs assume sufficient memory and stack space, including for recursive calls. A successful result covers the declared behavior and input domain. A failing proof may yield a kernel-confirmed counterexample. An unsuccessful witness search leaves the check failing. See the [development guide](LDD.md) for CI, exit codes and review practices.
