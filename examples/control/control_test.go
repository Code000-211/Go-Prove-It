package control

import "testing"

func TestArithmetic(t *testing.T) {
	for _, n := range []uint32{0, 1, 2, 3, 17, 32, 63, 1000, 65537} {
		k := uint64(n)
		if got, want := WeightedSquares(n), uint32(2*k*(k+1)*(2*k+1)/6); got != want {
			t.Fatalf("WeightedSquares(%d) = %d, want %d", n, got, want)
		}
		if got, want := OddSum(n), uint32((k/2)*(k/2)); got != want {
			t.Fatalf("OddSum(%d) = %d, want %d", n, got, want)
		}
		for _, limit := range []uint32{0, 1, 17, 65537} {
			last := max(uint64(min(n, limit)), 1) - 1
			want := uint32(last * (last + 1) * (2*last + 1) / 6)
			if got := CappedSquares(n, limit); got != want {
				t.Fatalf("CappedSquares(%d,%d) = %d, want %d", n, limit, got, want)
			}
		}
	}
	if Power(0, 0) != 1 || Power(4, 3) != 81 || Power(32, 2) != 0 || Power(2, ^uint32(0)) != 1 {
		t.Fatal("wrong power or wraparound")
	}
	if Factorial(0) != 1 || Factorial(5) != 120 || Factorial(13) != 1932053504 || Factorial(34) != 0 {
		t.Fatal("wrong factorial or wraparound")
	}
}

func TestFirstMatch(t *testing.T) {
	for _, tc := range []struct {
		xs       []uint32
		key, pos uint32
	}{
		{nil, 0, 0},
		{[]uint32{5, 0, 1, 0}, 0, 1},
		{[]uint32{8, 8, 7}, 8, 0},
		{[]uint32{3, 5, 7}, 7, 2},
		{[]uint32{3, 5, 7}, 4, 3},
	} {
		if BeforeKey(tc.xs, tc.key) != tc.pos || Contains(tc.xs, tc.key) != (tc.pos < uint32(len(tc.xs))) {
			t.Fatalf("incorrect match for %v in %v", tc.key, tc.xs)
		}
	}
}

func TestVisit(t *testing.T) {
	for rows := range uint32(6) {
		for columns := range uint32(7) {
			want := rows * columns
			if rows > 2 && columns > 3 {
				want = 42
			}
			if got := Visit(rows, columns); got != want {
				t.Fatalf("Visit(%d,%d) = %d, want %d", rows, columns, got, want)
			}
		}
	}
}
