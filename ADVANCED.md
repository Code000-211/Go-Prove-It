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

## Proving a recurrence

The checker translates a counted loop or a decreasing recursive call into a Lean function of the number of completed steps. **There is no step limit.** Omitting `max` asks for the whole representable input domain. The [induction examples](examples/induction/induction.go) include fixed and input-dependent loops, different word widths and recursion with a seed.

```sh
go run ./cmd/gpi check -spec examples/induction/gpi.json -json
go run ./cmd/gpi lean -spec examples/induction/gpi.json > Induction.lean
lean -DwarningAsError=true Induction.lean
```

Consider the contract `"expect": "wrap32(seed + 3*n)"` for this Go implementation.

```go
func AddThreeRec(n, seed uint32) uint32 {
    if n == 0 {
        return seed
    }
    return AddThreeRec(n-1, seed) + 3
}
```

The generated implementation starts at `seed`. Each successor adds three to the previous result and reduces it modulo 2³². For every prefix length `k ≤ n`, Lean proves that the result equals `(seed + 3*k) % 2^32`. The zero case checks the initial state. The successor case uses the induction hypothesis and the translated Go update. Specializing the result to `k = n` establishes the contract. The iterative `AddThree` follows the same argument.

A loop with several accumulators uses a tuple of their values. Within a step, assignments follow Go statement order. A checked slice read adds a safety obligation at every iteration where the read executes. For a slice of unknown length the model uses an index function with a bound on each element. Repeated reads at equal indices therefore agree.

## Automatic invariants for nested loops

Give the checker an input signature and a result contract. You do not need to annotate the Go loops. The [seven examples](examples/nested/nested.go) have [contracts](examples/nested/gpi.json) without input caps. Run them from the repository root.

```sh
go run ./cmd/gpi check -spec examples/nested/gpi.json -json
go run ./cmd/gpi lean -spec examples/nested/gpi.json > Nested.lean
lean -DwarningAsError=true Nested.lean
go test ./examples/nested
```

| Example | What the proof needs | Expected result |
| --- | --- | --- |
| `Grid` | A row adds `columns` cells. The area fits in a `uint64`. | `rows * columns` |
| `Triangle` | Row `i` includes the diagonal and adds `i+1` cells. | `triangle(n)` |
| `Volume` | Three inductions compose lines into layers and layers into a volume. | `x * y * z` |
| `RowCost` | Each row starts at zero and pays a surcharge on its first ten columns. | `wrap32(rows * (columns + min(columns, 10)))` |
| `ClippedArea` | A cell counts only when both index tests pass. | `wrap32(min(rows, height) * min(columns, width))` |
| `RunningTotal` | The updated counter feeds the sum and both values carry into the next row. | `wrap32(triangle(rows * columns))` |
| `RaggedSize` | The current slice element sets the inner trip count. | `wrap32(sum(widths))` |

For example, consider the two updates in `RunningTotal`.

```go
for range rows {
    for range columns {
        number++
        total += number
    }
}
```

Suppose a row starts with counter `a` and sum `b`. After `k` columns, the checker proposes a counter of `a+k` and a sum of `b+k*a+triangle(k)`, both modulo 2³². Here `triangle(k)` means `k*(k+1)/2`. Reversing the assignments would add the previous counter and change the triangular term to `triangle(k-1)`.

Lean first checks the inner base case and successor step against the translated Go body for any valid starting words. The outer induction applies that result with `k = columns` and proves the row's starting words satisfy the required bounds. After all rows the sum equals the triangular number of the area, reduced modulo 2³². Empty rows and zero columns follow from the same base cases.

The checker works from the inside out. It tries additive updates, sums of indices or slice elements, fixed multipliers, and simple conditional increments. It uses solved counters to infer dependent sums. For some directly returned values it can also try the contract at a shorter prefix. Each candidate is a proof obligation. A missing invariant or a solver timeout can leave a correct function `unproved`. A concrete mismatch must pass a separate Lean check before the CLI reports `counterexample`.

## Loop exits and nonlinear updates

The [control flow examples](examples/control/control.go) have [eight contracts](examples/control/gpi.json) and [ordinary Go tests](examples/control/control_test.go). No example uses a `max` assumption.

```sh
go run ./cmd/gpi check -spec examples/control/gpi.json -json
go run ./cmd/gpi lean -spec examples/control/gpi.json > Control.lean
lean -DwarningAsError=true Control.lean
go test ./examples/control
```

| Example | What changes inside the loop | Expected result |
| --- | --- | --- |
| `CappedSquares` | Break before adding the square at the limit | `wrap32(sumSquares(min(n, limit) - 1))` |
| `OddSum` | Skip even indices with `continue` | `wrap32((n / 2) * (n / 2))` |
| `BeforeKey` | Stop at the first matching slice element | `wrap32(indexOf(xs, key))` |
| `Contains` | Return from the loop on a match | `contains(xs, key)` |
| `Visit` | Return 42 from the inner loop at row 2, column 3 | `choose(rows > 2 && columns > 3, 42, wrap32(rows * columns))` |
| `WeightedSquares` | Increment two counters and multiply their new values | `wrap32(2 * sumSquares(n))` |
| `Power` | Multiply by a fixed input each time | `wrap32(pow(base, n))` |
| `Factorial` | Multiply by the one-based index | `wrap32(factorial(n))` |

### Where execution stops

An unlabeled `continue` skips the rest of the current iteration. The counter still advances. An unlabeled `break` finishes the nearest loop. A `return` evaluates its operand at that statement and passes the saved result through every enclosing loop. Updates before a jump take effect. Index checks follow precisely the paths on which a read executes, including reads in the jump condition and the return expression.

The Lean recurrence still takes a prefix length. Once a loop exits, later steps keep its state unchanged. This lets one induction cover both the running and finished cases. The checker tries to infer the first exit index from comparisons, combinations of guards, simple counters and slice equality searches. It must prove the resulting candidate against the actual transition. For example, the following loop counts the elements before a match.

```go
var count uint32
for _, v := range xs {
    if v == key {
        break
    }
    count++
}
return count
```

The contract `wrap32(indexOf(xs, key))` covers an empty slice, no match, duplicates and a first hit at position zero. The exported proof checks that the index is at most the length, a hit points to the key, and every earlier element differs. Moving `count++` before the test changes the result on a hit.

### Contract arithmetic

| Expression | Meaning |
| --- | --- |
| `indexOf(xs, key)` | Zero-based first match, or `len(xs)` when absent |
| `contains(xs, key)` | Whether `indexOf(xs, key) < len(xs)` |
| `sumSquares(n)`, `sumCubes(n)` | Sums of the squares or cubes of 1 through `n`, both zero at 0 |
| `pow(base, n)` | Natural exponentiation, with `pow(base, 0) = 1` |
| `factorial(n)` | Product of 1 through `n`, with `factorial(0) = 1` |
| `a / d`, `a % d` | Integer quotient and remainder for a positive constant divisor |

In a contract, subtraction saturates at zero. Thus `sumSquares(n - 1)` covers the half-open traversal `0 <= i < n`, including `n = 0`. Use `wrap8`, `wrap16`, `wrap32` or `wrap64` for the intended result width. Each Go operation still wraps at its own word width. A Go expression such as `a * b / 2` can overflow before division even when the final mathematical answer fits.

The synthesizer tries polynomial increments through degree three in the current index, including products of resolved counters. It also recognizes repeated multiplication by a fixed factor or by the next index. Lean checks the finite differences or product recurrence. More complex dependencies can remain `unproved`. A timeout, an unavailable invariant or an inconclusive witness search cannot earn `proved`.

## Supported loops and recursion

* Counted loops start at zero, compare with `<` and increment by one. The limit can be a constant, an unsigned input or `len(xs)`. Range loops can iterate over a slice or a supported nonnegative integer limit.
* Inner loops can also use an enclosing index `i`, a named unsigned slice element, an element such as `xs[i]` or a minimum such as `min(i, columns)`. The forms `j <= i`, `j < i+1` and `range i+1` include the diagonal. The enclosing index stays strictly below the maximum of its type. An inclusive comparison against an ordinary parameter can overflow the counter and is rejected.
* Bodies support fresh scalar locals, `if` and `if/else` blocks, and scalar updates using `=`, `+=`, `-=`, `*=`, `++` or `--`. Each iteration initializes its own locals. Shadowing and assignments to active indices, range values or limits are rejected. Unlabeled `break`, unlabeled `continue` and single-value returns are supported. Labeled jumps, `goto`, `switch`, `defer` and arbitrary while-style loops are outside this model.
* Go multiplication can use two variable unsigned operands. Division and remainder require a positive constant divisor. A contract uses decimal literals for these divisors. General nonlinear updates and arbitrary mutually dependent states can exceed the inference rules.
* Scalar recursion begins with `if n == 0 { return base }` and ends with a return expression containing one direct call to `F(n-1, ...)`. The first parameter must be unsigned. Other scalar arguments must be passed through unchanged. The translator checks that the argument decreases and that the step makes only one self-call.
* The 256-node expression limit applies to the symbolic recurrence, including the base and one step. Projections of the same loop share its definition. The proof size does not grow with the number of iterations. Some additional countdown and recursive slice patterns are recognized below.

## Specialized induction proofs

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

The following patterns use one input and one result of the same word width, or a slice of that word type. Replace `32` with `8`, `16`, `32` or `64` to match the type. These patterns also work with an optional domain restriction.

| Expectation | Loop with a zero-initialized accumulator | Recursive return after a zero or empty base case returning 0 |
| --- | --- | --- |
| `wrap32(sum(xs))` | `for _, x := range xs { s += x }` | `xs[0] + F(xs[1:])` |
| `n` | `for n > 0 { s++; n-- }` | `1 + F(n-1)` |
| `wrap32(triangle(n))` | `for n > 0 { s += n; n-- }` | `n + F(n-1)` |

The triangle function denotes `n * (n + 1) / 2` in natural numbers. The slice sum also accepts `for i := range xs` and `for i := 0; i < len(xs); i++` with `s += xs[i]`. The scalar countdown also accepts `n != 0` and a decrement in the post clause. The checker recognizes these shapes by inspecting typed syntax. In the general recurrence language, `triangle(n-1)` is useful for the sum of indices starting at zero.

## Domain restrictions and overflow

`max` is an optional inclusive upper bound on an unsigned argument or slice length. Existing contracts keep their bounds. The [advanced examples](examples/advanced/gpi.json) still restrict `Double` and `DoubleRec` to `n ≤ 4`. Both now use induction. The [new examples](examples/induction/gpi.json) show other choices.

| Return type and input | Contract | Scope |
| --- | --- | --- |
| `uint64` result, `uint32` input | `"expect": "2*n"` | All inputs |
| `uint32` result, `uint32` input | `"expect": "wrap32(2*n)"` | All inputs, including wraparound |
| `uint8` result, `uint8` input | `"expect": "2*n", "max": {"n": 120}` | Inputs through 120 |

The unrestricted mathematical contract `2*n` is false for a doubling function returning `uint32` on all `uint32` inputs. At `n = 2147483648`, Go returns 0 and the expectation is 4294967296. For simple sums the checker can confirm a large counterexample by first proving the closed form by induction, then checking the concrete disagreement in Lean.

The CLI reports `model` as `induction` for a successful recurrence proof and includes any `max` separately. Callers must establish the bounds. Treat adding or lowering a maximum as a contract change. An agent should never insert one to get a passing result.

## Read-only inputs

**Slices.** Use `[]bool` or an unsigned word slice. Both Go and the contract may use `len(xs)`, `xs[0]`, `xs[i]` and `xs[len(xs)-1]`. Indices can be nonnegative decimal literals, unsigned variables, loop indices, or the same slice's length minus a decimal literal. For a narrow unsigned index, the Go guard `int(i) < len(xs)` is supported when the conversion is lossless. For a numeric slice, `sum(xs)` denotes the unwrapped sum. Use `wrap8`, `wrap16`, `wrap32` or `wrap64` when wraparound is intended.

The expectation `choose(len(xs) > 0, xs[0], 0)` is defined at every length. A bare `xs[0]` is undefined on empty slices. Safety checks follow branch conditions, short-circuit evaluation and loop guards. Lean must prove the checks as part of the goal. A confirmed invalid index in the implementation can yield `got: "panic"`. A confirmed invalid index in the specification yields `unsupported`. Nil and empty slices are indistinguishable in these operations.

**Maps.** Keys and values can each be a Boolean or unsigned word. Use `m[k]` or `value, ok := m[k]` in Go. In a contract, `choose(has(m, k), m[k], fallback)` preserves a present zero. The key must be a matching scalar parameter, an in-range decimal literal or a Boolean literal. A missing key yields the zero value and a false presence flag, including in a nil map.

**Structs.** Pass a flat struct by value and select fields directly, as in `w.Enabled && w.Start <= position && position < w.End`. Fields must be named scalars. Anonymous structs are recorded in the signature. For a local named type, `gpi init` and `gpi add` also record an ordered `fields` array such as `["Window.Enabled bool", "Window.Start uint32", "Window.End uint32"]`. The checker rejects changes to that list even if the function signature still matches. Pointers, embedding, nested fields, methods, aliases and generic types are outside this model.

The model assumes stable inputs throughout the call. Outside slice traversals and sums, the checker records the elements and keys that the two expressions read. Equal indices or keys must agree. Counterexamples use these observations, with labels such as `len(xs)`, `xs[0]`, `m[k].present`, `m[k].value` and `w.Start`. For diagnostics on symbolic traversals, the checker tries concrete slices with up to three initial elements and a zero tail. An observation outside a slice's length is irrelevant to its contents. These samples and the diagnostic work budget affect only the search for counterexamples. There are at most 32 symbolic inputs, including fields, lengths, observed elements and two values per observed map key. General subslicing, writes, appends, map iteration and concurrent mutation are unsupported.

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
