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
