package ldd

import (
	"math/big"
	"strconv"
)

const (
	undefinedSpec = "undefined"
	panicResult   = "panic"
)

func findWitness(impl, spec *expr, widths []int, hints [][]string) (inputs []string, got, want string) {
	return (&target{impl: impl, spec: spec, widths: widths}).findWitness(hints)
}

func holds(checks []*expr, args []*big.Int) bool {
	for _, c := range checks {
		if evaluate(c, args).Sign() == 0 {
			return false
		}
	}
	return true
}

// This search only suggests witnesses. Lean must check the proposed values.
// A failed search says nothing about whether the contract holds.
func (t *target) findWitness(hints [][]string) (inputs []string, got, want string) {
	const limit = 512
	widths := t.widths
	args := make([]*big.Int, len(widths))
	tried := 0
	try := func() bool {
		tried++
		if !holds(t.assumptions, args) {
			return false
		}
		// Prefer a partial specification over a panic, and a panic over
		// an ordinary value mismatch. Never report values from unsafe reads.
		switch {
		case !holds(t.specSafety, args):
			got, want = "", undefinedSpec
		case got == panicResult:
			return false
		case !holds(t.safety, args):
			got, want = panicResult, formatValue(evaluate(t.spec, args), t.spec.bits)
		case inputs != nil:
			return false
		default:
			a, b := evaluate(t.impl, args), evaluate(t.spec, args)
			if a.Cmp(b) == 0 {
				return false
			}
			got, want = formatValue(a, t.impl.bits), formatValue(b, t.spec.bits)
		}
		inputs = make([]string, len(args))
		for i, v := range args {
			inputs[i] = formatValue(v, widths[i])
		}
		return want == undefinedSpec || len(t.specSafety) == 0 && (got == panicResult || len(t.safety) == 0)
	}

	// Treat solver output as untrusted, including its sizes and types.
hintsLoop:
	for _, hint := range hints[:min(32, len(hints))] {
		if len(hint) != len(widths) {
			continue
		}
		for i, s := range hint {
			if widths[i] == 0 {
				if s != "true" && s != "false" {
					continue hintsLoop
				}
				args[i] = truthValue(s == "true")
			} else {
				if len(s) > 20 {
					continue hintsLoop
				}
				n, err := strconv.ParseUint(s, 10, widths[i])
				if err != nil {
					continue hintsLoop
				}
				args[i] = new(big.Int).SetUint64(n)
			}
		}
		if try() {
			return
		}
	}

	// Probe neighborhoods of literal cutoffs as well as machine boundaries.
	var literals []uint64
	var collect func(*expr)
	collect = func(e *expr) {
		if e.op == "lit" && e.bits != 0 {
			if n, err := strconv.ParseUint(e.value, 10, 64); err == nil {
				literals = append(literals, n, n-1, n+1)
			}
		}
		for _, child := range e.args {
			collect(child)
		}
	}
	collect(t.spec)
	collect(t.impl)
	for _, checks := range [][]*expr{t.assumptions, t.specSafety, t.safety} {
		for _, c := range checks {
			collect(c)
		}
	}
	choices := make([][]*big.Int, len(widths))
	for i, w := range widths {
		maximum := uint64(1)<<w - 1
		if w == 0 {
			maximum = 1 // Bool
		}
		seen := map[uint64]bool{}
		for _, n := range append([]uint64{0, 1, maximum, maximum - 1, 2, maximum / 2, maximum/2 + 1}, literals...) {
			if n <= maximum && !seen[n] {
				choices[i] = append(choices[i], new(big.Int).SetUint64(n))
				seen[n] = true
			}
		}
	}

	// Try simultaneous extremes even if several parameters exhaust the budget.
	for _, j := range []int{1, 2, 0} {
		for i, values := range choices {
			args[i] = values[min(j, len(values)-1)]
		}
		if try() {
			return
		}
	}

	// Vary every parameter before spending the rest of the budget on tuples.
	for j := 1; tried < limit; j++ {
		more := false
		for i, values := range choices {
			if j < len(values) {
				more = true
				args[i] = values[j]
				if try() || tried == limit {
					return
				}
				args[i] = values[0]
			}
		}
		if !more {
			break
		}
	}
	var visit func(int) bool
	visit = func(i int) bool {
		if i == len(args) {
			return try() || tried == limit
		}
		for _, v := range choices[i] {
			args[i] = v
			if visit(i + 1) {
				return true
			}
		}
		return false
	}
	visit(0)
	return
}

// Internally Booleans are 0 and 1. Treat all input and child values as immutable.
func truthValue(b bool) *big.Int {
	if b {
		return big.NewInt(1)
	}
	return new(big.Int)
}

func formatValue(n *big.Int, bits int) string {
	if bits == 0 {
		return strconv.FormatBool(n.Sign() != 0)
	}
	return n.String()
}

func evaluate(e *expr, args []*big.Int) *big.Int {
	switch e.op {
	case "var":
		return args[e.index]
	case "lit":
		if e.bits == 0 {
			return truthValue(e.value == "true")
		}
		n, _ := new(big.Int).SetString(e.value, 10)
		return n
	}

	a := evaluate(e.args[0], args)
	switch e.op {
	case "wrap":
		return new(big.Int).Mod(a, new(big.Int).Lsh(big.NewInt(1), uint(e.index)))
	case "!":
		return truthValue(a.Sign() == 0)
	case "if":
		if a.Sign() != 0 {
			return evaluate(e.args[1], args)
		}
		return evaluate(e.args[2], args)
	}
	b := evaluate(e.args[1], args)
	n := new(big.Int)
	switch e.op {
	case "&&":
		return truthValue(a.Sign() != 0 && b.Sign() != 0)
	case "||":
		return truthValue(a.Sign() != 0 || b.Sign() != 0)
	case "==":
		return truthValue(a.Cmp(b) == 0)
	case "!=":
		return truthValue(a.Cmp(b) != 0)
	case "<":
		return truthValue(a.Cmp(b) < 0)
	case "<=":
		return truthValue(a.Cmp(b) <= 0)
	case ">":
		return truthValue(a.Cmp(b) > 0)
	case ">=":
		return truthValue(a.Cmp(b) >= 0)
	case "min":
		if a.Cmp(b) < 0 {
			return a
		}
		return b
	case "max":
		if a.Cmp(b) > 0 {
			return a
		}
		return b
	case "+":
		n.Add(a, b)
	case "-":
		n.Sub(a, b)
	case "*":
		n.Mul(a, b)
	default:
		panic("unknown checked operator: " + e.op)
	}
	if e.bits > 0 {
		n.Mod(n, new(big.Int).Lsh(big.NewInt(1), uint(e.bits)))
	} else if n.Sign() < 0 {
		n.SetInt64(0) // Nat subtraction saturates.
	}
	return n
}
