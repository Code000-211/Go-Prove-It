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

// This budget affects only the search for examples. A skipped input can never
// discharge a proof or serve as evidence of a mismatch.
const maxDiagnosticOps = 16384

type diagnostic struct {
	observe    func(*flowHead, []*big.Int)
	slots, ref []*big.Int
	index      *big.Int
	series     *series
	trace      traceLength
	args       []*big.Int
	left       int
	frames     []diagnosticFrame
}

type diagnosticFrame struct {
	iter *big.Int
	prev []*big.Int
}

func (d *diagnostic) holds(checks []*expr) (holds, evaluated bool) {
	for _, c := range checks {
		n := d.eval(c)
		if n == nil {
			return false, false
		}
		if n.Sign() == 0 {
			return false, true
		}
	}
	return true, true
}

// Keep each evaluation local. A skipped tuple (empty expected value) cannot
// overwrite part of a previous result. Prefer an undefined spec over a panic,
// and a panic over an ordinary value mismatch.
func (d *diagnostic) candidate(t *target, prior string) (string, string) {
	if allowed, _ := d.holds(t.assumptions); !allowed {
		return "", ""
	}
	specOK, complete := d.holds(t.specSafety)
	if !complete {
		return "", ""
	}
	if !specOK {
		return "", undefinedSpec
	}
	if prior == panicResult {
		return "", ""
	}
	if t.flow != nil {
		want := d.eval(t.spec)
		if want == nil {
			return "", ""
		}
		got, trace := d.execute(t.flow)
		w := formatValue(want, t.result)
		if got == "" || got == w || prior != "" && got != panicResult && got != cycleResult {
			return "", ""
		}
		d.trace = trace
		return got, w
	}
	safe, complete := d.holds(t.safety)
	if !complete || safe && prior != "" {
		return "", ""
	}
	b := d.eval(t.spec)
	if b == nil {
		return "", ""
	}
	if !safe {
		return panicResult, formatValue(b, t.spec.bits)
	}
	a := d.eval(t.impl)
	if a == nil || a.Cmp(b) == 0 {
		return "", ""
	}
	return formatValue(a, t.impl.bits), formatValue(b, t.spec.bits)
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
		d := diagnostic{args: args, left: maxDiagnosticOps, series: t.series}
		candidate, expected := d.candidate(t, got)
		if expected == "" {
			return false
		}
		got, want = candidate, expected
		if t.flow != nil {
			t.flow.witness = d.trace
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
	counts := make([]bool, len(widths))
	usesFold := false
	seenExpr := map[*expr]bool{}
	var collect func(*expr)
	collect = func(e *expr) {
		if seenExpr[e] {
			return
		}
		seenExpr[e] = true
		if e.op == "fold" {
			usesFold = true
			if count := e.args[0]; count.op == "var" {
				counts[count.index] = true
			}
		}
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
	if t.flow != nil {
		t.flow.expressions(collect)
		if t.series != nil {
			for _, x := range t.series.step {
				collect(x)
			}
		}
	} else {
		collect(t.impl)
	}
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

	// Try small but nontrivial loop lengths with both unit and maximal
	// elements. Cartesian enumeration often spends its budget at length 0.
	if usesFold {
		for _, count := range []int64{0, 1, 2, 3, 4, 8, 16, 17, 32, 64, 100, 127, 128} {
			for _, j := range []int{1, 2} {
				for i, v := range choices {
					args[i] = v[min(j, len(v)-1)]
					if counts[i] {
						args[i] = big.NewInt(count)
					}
				}
				if try() {
					return
				}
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
	return (&diagnostic{args: args, left: maxDiagnosticOps}).eval(e)
}

// Evaluate simultaneous state transitions. allSteps checks the condition
// before each transition, using the very same previous state as the step.
func (d *diagnostic) fold(e, condition *expr) *big.Int {
	if condition == nil && len(e.args) == 3 {
		if p := e.progress(0, e.args[0]); p != nil {
			return d.eval(p)
		}
	}
	count := d.eval(e.args[0])
	if count == nil || !count.IsInt64() || count.Int64() > int64(d.left) {
		return nil
	}
	size := (len(e.args) - 1) / 2
	state, next := make([]*big.Int, size), make([]*big.Int, size)
	for i, init := range e.args[1 : size+1] {
		state[i] = d.eval(init)
		if state[i] == nil {
			return nil
		}
	}
	frames := d.frames
	depth := e.depth()
	d.frames = append(frames[:depth:depth], diagnosticFrame{})
	defer func() { d.frames = frames }()
	for i := int64(0); i < count.Int64(); i++ {
		d.frames[depth] = diagnosticFrame{big.NewInt(i), state}
		if condition != nil {
			if ok := d.eval(condition); ok == nil || ok.Sign() == 0 {
				return ok
			}
		}
		for j, step := range e.args[size+1:] {
			next[j] = d.eval(step)
			if next[j] == nil {
				return nil
			}
		}
		state, next = next, state
	}
	if condition != nil {
		return truthValue(true)
	}
	return state[e.index]
}

func (d *diagnostic) eval(e *expr) *big.Int {
	if d.left <= 0 {
		return nil
	}
	d.left--
	switch e.op {
	case "var":
		return d.args[e.index]
	case "slot":
		return d.slots[e.index]
	case "refIndex":
		return d.index
	case "refValue":
		return d.ref[e.index]
	case "prev":
		return d.frames[e.depth()].prev[e.index]
	case "iter":
		return d.frames[e.depth()].iter
	case "fold":
		return d.fold(e, nil)
	case "allSteps":
		return d.fold(e.args[0], e.args[1])
	case "lit":
		if e.bits == 0 {
			return truthValue(e.value == "true")
		}
		n, _ := new(big.Int).SetString(e.value, 10)
		return n
	}

	a := d.eval(e.args[0])
	if a == nil {
		return nil
	}
	switch e.op {
	case "term":
		return d.term(e, a)
	case "factorial":
		if !a.IsUint64() || a.Uint64() > 1024 {
			return nil
		}
		return new(big.Int).MulRange(1, a.Int64())
	case "sumSquares":
		if a.BitLen() > 4096 {
			return nil
		}
		n := new(big.Int).Add(a, big.NewInt(1))
		m := new(big.Int).Add(new(big.Int).Lsh(a, 1), big.NewInt(1))
		return n.Mul(n, a).Mul(n, m).Quo(n, big.NewInt(6))
	case "triangle", "sumCubes":
		if a.BitLen() > 4096 {
			return nil
		} // Bound growth under repeated squaring.
		n := new(big.Int).Add(a, big.NewInt(1))
		n.Mul(n, a).Rsh(n, 1)
		if e.op == "sumCubes" {
			n.Mul(n, n)
		}
		return n
	case "find":
		key := d.eval(e.args[1])
		if key == nil {
			return nil
		}
		for i, sample := range e.args[2:] {
			if a.IsUint64() && uint64(i) >= a.Uint64() {
				return a
			}
			v := d.eval(sample)
			if v == nil {
				return nil
			}
			if v.Cmp(key) == 0 {
				return big.NewInt(int64(i))
			}
		}
		// Unsampled cells in concrete witnesses are all zero.
		if key.Sign() == 0 && a.Cmp(big.NewInt(int64(len(e.args)-2))) > 0 {
			return big.NewInt(int64(len(e.args) - 2))
		}
		return a
	case "read", "sum":
		// Only the attached samples can be nonzero. Even for a huge length
		// or index, never allocate or iterate over the full slice.
		samples := e.args[1:]
		if e.op == "read" {
			if !a.IsUint64() || a.Uint64() >= uint64(len(samples)) {
				return new(big.Int)
			}
			return d.eval(samples[a.Uint64()])
		}
		n := new(big.Int)
		for i, sample := range samples {
			if a.IsUint64() && uint64(i) >= a.Uint64() {
				break
			}
			v := d.eval(sample)
			if v == nil {
				return nil
			}
			n.Add(n, v)
		}
		return n
	case "wrap":
		return new(big.Int).Mod(a, new(big.Int).Lsh(big.NewInt(1), uint(e.index)))
	case "!":
		return truthValue(a.Sign() == 0)
	case "if":
		if a.Sign() != 0 {
			return d.eval(e.args[1])
		}
		return d.eval(e.args[2])
	}
	if e.op == "&&" && a.Sign() == 0 || e.op == "||" && a.Sign() != 0 {
		return a
	}
	b := d.eval(e.args[1])
	if b == nil {
		return nil
	}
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
	case "sumPowers":
		if !a.IsInt64() || a.Int64() > int64(d.left) || !b.IsInt64() || b.Int64() > 1024 {
			return nil
		}
		for i := int64(1); i <= a.Int64(); i++ {
			d.left--
			n.Add(n, new(big.Int).Exp(big.NewInt(i), b, nil))
		}
	case "gcd":
		n.GCD(nil, nil, a, b)
	case "pow":
		// Avoid expanding an unbounded natural during witness search.
		if !b.IsUint64() || b.Uint64() > 16384 || a.BitLen() > 16384 || b.Uint64()*uint64(a.BitLen()) > 65536 {
			return nil
		}
		n.Exp(a, b, nil)
	case "/", "%":
		if b.Sign() == 0 {
			return nil
		}
		if e.op == "/" {
			n.Quo(a, b)
		} else {
			n.Mod(a, b)
		}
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
