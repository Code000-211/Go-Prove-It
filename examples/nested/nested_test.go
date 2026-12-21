package nested

import "testing"

func TestNestedExamples(t *testing.T) {
	// Run real Go loops at both sides of the row discount and the
	// diagonal. The largest running total wraps a uint32.
	for _, n := range []uint32{0, 1, 7, 18, 320} {
		if got, want := Triangle(n), uint64(n)*(uint64(n)+1)/2; got != want {
			t.Fatalf("Triangle(%d) = %d, want %d", n, got, want)
		}
		for _, m := range []uint32{0, 1, 9, 10, 11, 320} {
			area := uint64(n) * uint64(m)
			if got := Grid(n, m); got != area {
				t.Fatalf("Grid(%d, %d) = %d, want %d", n, m, got, area)
			}
			if got, want := Volume(uint16(n), uint16(m), 3), 3*area; got != want {
				t.Fatalf("Volume(%d, %d, 3) = %d, want %d", n, m, got, want)
			}
			if got, want := RowCost(n, m), n*(m+min(m, 10)); got != want {
				t.Fatalf("RowCost(%d, %d) = %d, want %d", n, m, got, want)
			}
			if got, want := ClippedArea(n, m, 7, 10), min(n, 7)*min(m, 10); got != want {
				t.Fatalf("ClippedArea(%d, %d, 7, 10) = %d, want %d", n, m, got, want)
			}
			if got, want := RunningTotal(n, m), uint32(area*(area+1)/2); got != want {
				t.Fatalf("RunningTotal(%d, %d) = %d, want %d", n, m, got, want)
			}
		}
	}
	if RaggedSize(nil) != 0 || RaggedSize([]uint32{3, 0, 17, 1}) != 21 {
		t.Fatal("unexpected count for empty or uneven rows")
	}
}
