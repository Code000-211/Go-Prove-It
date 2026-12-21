package advanced

import (
	"math"
	"testing"
)

func TestSums(t *testing.T) {
	for _, tc := range []struct {
		xs   []uint32
		want uint32
	}{
		{nil, 0},
		{[]uint32{}, 0},
		{[]uint32{1, 2, 3, 4, 5}, 15},
		{[]uint32{math.MaxUint32, 1}, 0},
		{[]uint32{math.MaxUint32, math.MaxUint32, 3}, 1},
	} {
		if a, b := Sum(tc.xs), SumRec(tc.xs); a != tc.want || b != tc.want {
			t.Errorf("sum of %v: loop=%d recursion=%d want %d", tc.xs, a, b, tc.want)
		}
	}
}

func TestDouble(t *testing.T) {
	for n := uint32(0); n <= 4; n++ {
		if a, b := Double(n), DoubleRec(n); a != 2*n || b != 2*n {
			t.Errorf("double %d: loop=%d recursion=%d want %d", n, a, b, 2*n)
		}
	}
}

func TestFirstOrZero(t *testing.T) {
	if FirstOrZero(nil) != 0 || FirstOrZero([]uint16{}) != 0 || FirstOrZero([]uint16{42, 17}) != 42 {
		t.Fatal("expected a safe read of the first element or zero")
	}
}

func TestLookup(t *testing.T) {
	m := map[uint8]uint16{1: 0, 2: 99}
	if Lookup(nil, 1, 7) != 7 || Lookup(m, 0, 7) != 7 || Lookup(m, 1, 7) != 0 || Lookup(m, 2, 7) != 99 {
		t.Fatal("fallback must distinguish missing keys from present zero values")
	}
}

func TestContains(t *testing.T) {
	w := Window{Enabled: true, Start: 5, End: 10}
	if Contains(w, 4) || !Contains(w, 5) || !Contains(w, 9) || Contains(w, 10) {
		t.Fatal("expected the half-open interval [5, 10)")
	}
	w.Enabled = false
	if Contains(w, 6) {
		t.Fatal("a disabled window should be empty")
	}
}

func TestParallelMax(t *testing.T) {
	for _, xs := range [][4]uint32{{}, {1, 2, 3, 4}, {5, 5, 5, 5}, {1, math.MaxUint32, 10, 0}} {
		a, b, c, d := xs[0], xs[1], xs[2], xs[3]
		if got, want := ParallelMax(a, b, c, d), max(a, b, c, d); got != want {
			t.Errorf("max of %v: got %d want %d", xs, got, want)
		}
	}
}
