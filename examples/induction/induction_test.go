package induction

import (
	"math"
	"testing"
)

func TestAddThree(t *testing.T) {
	for _, tc := range []struct{ n, seed uint32 }{
		{0, 17},
		{1, math.MaxUint32 - 2},
		{17, 200},
		{1000, math.MaxUint32},
	} {
		want := uint32(uint64(tc.seed) + 3*uint64(tc.n))
		loop, rec := AddThree(tc.n, tc.seed), AddThreeRec(tc.n, tc.seed)
		if loop != want || rec != want {
			t.Errorf("n=%d seed=%d: loop=%d recursion=%d want %d", tc.n, tc.seed, loop, rec, want)
		}
	}
}

func TestWide(t *testing.T) {
	for _, n := range []uint32{0, 1, 17, 1000} {
		want := 2 * uint64(n)
		if loop, rec := Wide(n), WideRec(n); loop != want || rec != want {
			t.Errorf("n=%d: loop=%d recursion=%d want %d", n, loop, rec, want)
		}
	}
}

func TestFixed(t *testing.T) {
	if got := Fixed(); got != 3000 {
		t.Errorf("Fixed() = %d, want 3000", got)
	}
}

func TestBoundedRec(t *testing.T) {
	for n := 0; n <= 120; n++ {
		if got := BoundedRec(uint8(n)); int(got) != 2*n {
			t.Errorf("BoundedRec(%d) = %d, want %d", n, got, 2*n)
		}
	}
}
