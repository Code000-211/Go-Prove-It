package ldd

import (
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func recursionCase(t *testing.T, src, expect string, limits map[string]uint64) (*target, error) {
	t.Helper()
	dir, err := os.MkdirTemp(".", "test-rec-*")
	if err != nil {
		t.Fatal(err)
	}
	defer os.RemoveAll(dir)
	file := filepath.Join(dir, "f.go")
	if err := os.WriteFile(file, []byte("package p\nfunc F"+src), 0600); err != nil {
		t.Fatal(err)
	}
	c, err := Draft(file, "F")
	if err != nil {
		t.Fatal(err)
	}
	c.Expect, c.Max = expect, limits
	return prepare(c)
}

func TestScalarRecurrence(t *testing.T) {
	const source = "(n, seed uint8) uint8 { if n == 0 { return n+seed }; return F(n-1, seed) + n }"
	for _, limits := range []map[string]uint64{nil, {"n": 0}, {"n": 1}, {"n": 16}, {"n": 255}, {"seed": 4}} {
		x, err := recursionCase(t, source, "seed", limits)
		if err != nil {
			t.Fatal(err)
		}
		if x.recursive != nil || len(x.assumptions) != len(limits) || x.induction != "" {
			t.Fatal("the step binding must be local and the domain must follow the contract")
		}
		if len(x.folds) != 1 || x.folds[0] != x.impl || x.impl.op != "fold" || x.impl.index != 0 || x.impl.bits != 8 || len(x.impl.args) != 3 {
			t.Fatalf("expected one scalar fold with limits %v", limits)
		}
		count, base, step := x.impl.args[0], x.impl.args[1], x.impl.args[2]
		if count.op != "var" || count.index != 0 || base.op != "+" || base.args[0].value != "0" || base.args[1].index != 1 {
			t.Fatal("expected a fold over n with n set to zero in the base")
		}
		if step.op != "+" || step.args[0].op != "prev" || step.args[0].bits != 8 {
			t.Fatal("expected the previous result at the recursive call")
		}
		succ := step.args[1]
		if succ.op != "+" || succ.bits != 8 || succ.args[0].op != "iter" || succ.args[1].value != "1" {
			t.Fatal("expected n to be the successor of the fold index")
		}
		for _, n := range []uint64{0, 1, 2, 16, 17, 128, 255} {
			if max, ok := limits["n"]; ok && n > max {
				continue
			}
			for _, seed := range []uint64{0, 1, 4, 50, 254, 255} {
				if max, ok := limits["seed"]; ok && seed > max {
					continue
				}
				args := []*big.Int{big.NewInt(int64(n)), big.NewInt(int64(seed))}
				want := uint8(seed + n*(n+1)/2)
				if got := evaluate(x.impl, args); got == nil || got.Uint64() != uint64(want) {
					t.Fatalf("n=%d seed=%d got=%v want=%d", n, seed, got, want)
				}
			}
		}
	}
}

func TestRecurrenceLargeDomain(t *testing.T) {
	flip, err := recursionCase(t, "(n uint64, b bool) bool { if n == 0 { return b }; return !F(n-1, b) }", "b", map[string]uint64{"n": ^uint64(0)})
	if err != nil {
		t.Fatal(err)
	}
	if flip.impl.op != "fold" || flip.impl.bits != 0 || flip.impl.args[0].bits != 64 || flip.impl.args[2].args[0].bits != 0 {
		t.Fatal("the result width must be independent of the iteration width")
	}
	for _, i := range []int64{0, 1, 2, 3, 17, 100, 255} {
		if got := evaluate(flip.impl, []*big.Int{big.NewInt(i), big.NewInt(1)}); got == nil || got.Int64() != 1-i%2 {
			t.Fatalf("wrong recursive Boolean result for %d", i)
		}
	}
	// This body used to exceed the expanded expression limit after five steps.
	long := "(n, x uint8) uint8 { if n == 0 { return x }; return " + strings.Repeat("x + ", 60) + "F(n-1, x) }"
	if x, err := recursionCase(t, long, "x", nil); err != nil || x.impl.op != "fold" {
		t.Fatalf("step should be lowered only once: %v", err)
	}
}

func TestRejectBadRecursion(t *testing.T) {
	const signature = "(n, x uint8) uint8 "
	const guard = "{ if n == 0 { return x }; return "
	const valid = signature + guard + "1 + F(n-1, x) }"
	zeroBound := map[string]uint64{"n": 0}
	for _, spec := range []struct {
		src string
		max map[string]uint64
	}{
		{valid, map[string]uint64{"n": 256}},
		{signature + guard + "F(n, x) }", nil},
		{signature + guard + "F(n, x) }", zeroBound},
		{signature + guard + "F(n-2, x) }", zeroBound},
		{signature + guard + "F(n-1, x+1) }", zeroBound},
		{signature + guard + "F(n-1, x) + F(n-1, x) }", zeroBound},
		{signature + guard + "F(n-1, x) / 2 }", zeroBound},
		{signature + "{ if n == 0 { return F(n-1, x) }; return x }", zeroBound},
		{signature + "{ if x == 0 { return x }; return F(n-1, x) }", zeroBound},
		{signature + "{ if n:=x; n == 0 { return x }; return F(n-1, x) }", zeroBound},
		{signature + guard + strings.Repeat("x + ", 129) + "F(n-1, x) }", zeroBound},
		{signature + "{ if n == 0 { return " + strings.Repeat("x + ", 129) + "x }; return F(n-1, x) }", nil},
	} {
		if _, err := recursionCase(t, spec.src, "x", spec.max); err == nil {
			t.Errorf("accepted %s with max %v", spec.src, spec.max)
		}
	}
}
