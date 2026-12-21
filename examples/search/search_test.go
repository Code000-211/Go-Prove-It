package search

import "testing"

func TestSearchExamples(t *testing.T) {
	for _, a := range []uint16{0, 1, 6, 7, 8, 17, 1000, 65535} {
		for _, b := range []uint16{0, 1, 17, 65535} {
			if got := Drain(a, b); got != a+b {
				t.Fatalf("Drain(%d, %d) = %d", a, b, got)
			}
			if got := Refill(uint32(a), uint32(b)); got != 0 {
				t.Fatalf("Refill(%d, %d) = %d", a, b, got)
			}
			if got := Advance(uint32(a), uint32(b)); got != uint32(a)+uint32(b) {
				t.Fatalf("Advance(%d, %d) = %d", a, b, got)
			}
		}
		if got := Batches(uint32(a)); got != uint32(a)/7 {
			t.Fatalf("Batches(%d) = %d", a, got)
		}
	}
	for i := range 256 {
		if got := Restart(uint8(i)); got != uint8(i) {
			t.Fatalf("Restart(%d) = %d", i, got)
		}
	}
}
