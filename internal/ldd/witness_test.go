package ldd

import (
	"math/big"
	"slices"
	"strings"
	"testing"
)

func TestWitnessArithmetic(t *testing.T) {
	x := &expr{op: "var", bits: 64, index: 0}
	one := &expr{op: "lit", bits: -1, value: "1"}
	const max = "18446744073709551615"
	for _, test := range []struct {
		op          string
		bits        int
		input, want string
	}{
		{"+", 64, max, "0"},
		{"+", -1, max, "18446744073709551616"},
		{"-", 8, "0", "255"},
		{"-", -1, "0", "0"},
		{"<=", 0, "0", "true"},
		{"<", 0, "1", "false"},
		{">", 0, max, "true"},
		{">=", 0, "1", "true"},
		{"==", 0, "1", "true"},
		{"!=", 0, "0", "true"},
		{"max", -1, "0", "1"},
		{"min", -1, max, "1"},
	} {
		e := &expr{op: test.op, bits: test.bits, args: []*expr{x, one}}
		v, _ := new(big.Int).SetString(test.input, 10)
		if got := formatValue(evaluate(e, []*big.Int{v}), test.bits); got != test.want || v.String() != test.input {
			t.Errorf("%s %s 1 (%d bits) = %s, want %s, input now %s", test.input, test.op, test.bits, got, test.want, v)
		}
	}
}

func TestWitnessIntermediateOverflow(t *testing.T) {
	x := &expr{op: "var", bits: 8}
	two := &expr{op: "lit", bits: -1, value: "2"}
	mul := &expr{op: "*", bits: 8, args: []*expr{x, two}}
	impl := &expr{op: "<", bits: 0, args: []*expr{mul, x}}
	spec := &expr{op: "lit", bits: 0, value: "false"}
	hints := [][]string{{}, {"256"}, {"-1"}, {strings.Repeat("9", 100)}, {"8"}, {"129"}}
	inputs, got, want := findWitness(impl, spec, []int{8}, hints)
	if !slices.Equal(inputs, []string{"129"}) || got != "true" || want != "false" {
		t.Fatalf("unexpected witness %v: got %s want %s", inputs, got, want)
	}
}

func TestWitnessThresholdAndBool(t *testing.T) {
	flag := &expr{op: "var", bits: 0, index: 0}
	n := &expr{op: "var", bits: 32, index: 1}
	cutoff := &expr{op: "lit", bits: -1, value: "120"}
	lt := &expr{op: "<", bits: 0, args: []*expr{n, cutoff}}
	le := &expr{op: "<=", bits: 0, args: []*expr{n, cutoff}}
	impl := &expr{op: "&&", bits: 0, args: []*expr{flag, lt}}
	spec := &expr{op: "if", bits: 0, args: []*expr{flag, le, flag}}
	inputs, got, want := findWitness(impl, spec, []int{0, 32}, [][]string{{"yes", "120"}})
	if !slices.Equal(inputs, []string{"true", "120"}) || got != "false" || want != "true" {
		t.Fatalf("unexpected witness %v: got %s want %s", inputs, got, want)
	}
	spec.args[1] = lt
	if inputs, _, _ := findWitness(impl, spec, []int{0, 32}, nil); inputs != nil {
		t.Fatalf("unexpected mismatch: %v", inputs)
	}
}

func TestDiagnosticFold(t *testing.T) {
	n := &expr{op: "var", bits: 64}
	i := &expr{op: "iter", bits: 64}
	a, b := &expr{op: "prev", bits: 8}, &expr{op: "prev", bits: 8, index: 1}
	// Swap simultaneously. Sequential updates would lose a's old value.
	swap := node("fold", 8, n, num(4, 8), num(9, 8), b, a)
	swap.index = 1
	for _, count := range []int64{0, 1, 2, 17, 100, 255} {
		args := []*big.Int{big.NewInt(count)}
		if got := evaluate(swap, args); got.Int64() != 9-5*(count%2) {
			t.Fatalf("step %d: swap returned %s", count, got)
		}
	}
	// The condition sees both the iteration index and the pre-step state.
	up := node("fold", 8, n, num(0, 8), node("+", 8, a, num(1, 8)))
	cond := node("allSteps", 0, up, node("&&", 0, node("==", 0, i, a), node("<", 0, i, num(17, 64))))
	for _, count := range []int64{0, 1, 17, 18} {
		if ok := evaluate(cond, []*big.Int{big.NewInt(count)}).Sign() != 0; ok != (count <= 17) {
			t.Fatalf("allSteps at %d: %t", count, ok)
		}
	}
}

func TestDiagnosticSamples(t *testing.T) {
	n := &expr{op: "var", bits: 64}
	i := &expr{op: "iter", bits: 64}
	a := &expr{op: "prev", bits: 8}
	first := &expr{op: "var", index: 1, bits: 8}
	read := node("read", 8, i, first, num(1, 8))
	add := node("fold", 8, n, num(0, 8), node("+", 8, a, read))
	sum := node("sum", -1, n, first, num(1, 8))
	in, got, want := findWitness(add, sum, []int{64, 8}, nil)
	if !slices.Equal(in, []string{"2", "255"}) || got != "0" || want != "256" {
		t.Fatalf("slice overflow: %v %s %s", in, got, want)
	}
	for _, count := range []int64{0, 1, 2, 17, 100} {
		args := []*big.Int{big.NewInt(count), big.NewInt(41)}
		if evaluate(sum, args).Cmp(evaluate(add, args)) != 0 {
			t.Fatalf("sampled sum mismatch at count %d", count)
		}
	}
	huge := new(big.Int).Lsh(big.NewInt(1), 100)
	if evaluate(sum, []*big.Int{huge, big.NewInt(3)}).Int64() != 4 {
		t.Fatal("expected zero beyond attached samples")
	}
	if evaluate(node("read", 8, n), []*big.Int{huge}).Sign() != 0 {
		t.Fatal("unsampled read must return zero")
	}
}

func TestDiagnosticBudget(t *testing.T) {
	n := &expr{op: "var", bits: 64}
	i := &expr{op: "iter", bits: 64}
	prev := &expr{op: "prev", bits: 64}
	step := node("+", 64, prev, node("+", 64, i, num(1, 64)))
	fold := node("fold", 64, n, num(0, 64), step)
	triangle := node("triangle", -1, n)
	huge := new(big.Int).SetUint64(^uint64(0))
	if evaluate(fold, []*big.Int{huge}) != nil {
		t.Fatal("diagnostic loop exceeded budget")
	}
	if evaluate(triangle, []*big.Int{huge}).String() != "170141183460469231722463931679029329920" {
		t.Fatal("triangle must use unbounded arithmetic")
	}
	hints := [][]string{{huge.String()}}
	if in, got, want := findWitness(fold, triangle, []int{64}, hints); in != nil || got != "" || want != "" {
		t.Fatalf("budget exhaustion manufactured a witness: %v %s %s", in, got, want)
	}
	// An oversized probe must not overwrite an earlier mismatch or create
	// a spurious panic on a safety obligation.
	x := &target{widths: []int{64}, impl: fold, spec: num(0, 64), safety: []*expr{node("allSteps", 0, fold, node("==", 0, i, i))}}
	in, got, want := x.findWitness([][]string{{"17"}, {huge.String()}})
	if !slices.Equal(in, []string{"17"}) || got != "153" || want != "0" {
		t.Fatalf("stale tuple: %v %s %s", in, got, want)
	}
}
