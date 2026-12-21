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

func TestBoundedRecursion(t *testing.T) {
	const source = "(n, seed uint8) uint8 { if n == 0 { return n+seed }; return F(n-1, seed) + n }"
	for _, bound := range []uint64{0, 1, maxSteps} {
		x, err := recursionCase(t, source, "seed", map[string]uint64{"n": bound})
		if err != nil {
			t.Fatal(err)
		}
		if x.recursive != nil || len(x.assumptions) != 1 || x.induction != "" {
			t.Fatal("recursion was not scoped to the bounded implementation")
		}
		for n := uint64(0); n <= bound; n++ {
			for seed := uint64(0); seed < 256; seed++ {
				args := []*big.Int{big.NewInt(int64(n)), big.NewInt(int64(seed))}
				want := uint8(seed + n*(n+1)/2)
				if got := evaluate(x.impl, args).Uint64(); got != uint64(want) {
					t.Fatalf("n=%d seed=%d got=%d want=%d", n, seed, got, want)
				}
			}
		}
	}
	flip, err := recursionCase(t, "(n uint16, b bool) bool { if n == 0 { return b }; return !F(n-1, b) }", "b", map[string]uint64{"n": 3})
	if err != nil {
		t.Fatal(err)
	}
	for i := int64(0); i <= 3; i++ {
		if got := evaluate(flip.impl, []*big.Int{big.NewInt(i), big.NewInt(1)}); got.Int64() != 1-i%2 {
			t.Fatalf("wrong recursive Boolean result for %d", i)
		}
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
		{valid, nil},
		{valid, map[string]uint64{"x": 4}},
		{valid, map[string]uint64{"n": maxSteps + 1}},
		{signature + guard + "F(n, x) }", zeroBound},
		{signature + guard + "F(n-2, x) }", zeroBound},
		{signature + guard + "F(n-1, x+1) }", zeroBound},
		{signature + guard + "F(n-1, x) + F(n-1, x) }", zeroBound},
		{signature + guard + "F(n-1, x) / 2 }", zeroBound},
		{signature + "{ if n == 0 { return F(n-1, x) }; return x }", zeroBound},
		{signature + "{ if x == 0 { return x }; return F(n-1, x) }", zeroBound},
		{signature + "{ if n:=x; n == 0 { return x }; return F(n-1, x) }", zeroBound},
		{signature + guard + strings.Repeat("x + ", 60) + "F(n-1, x) }", map[string]uint64{"n": 5}},
	} {
		if _, err := recursionCase(t, spec.src, "x", spec.max); err == nil {
			t.Errorf("accepted %s with max %v", spec.src, spec.max)
		}
	}
}
