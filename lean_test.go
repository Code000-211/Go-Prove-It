package lean_test

import (
	"math"
	"math/bits"
	"math/rand"
	"sync"
	"testing"

	"github.com/Code000-211/Go-Prove-It"
	"github.com/Code000-211/Go-Prove-It/bounds"
)

func TestInBounds(t *testing.T) {
	const max = math.MaxUint64
	for _, test := range []struct {
		offset, count, size uint64
		want                bool
	}{
		{0, 0, 0, true},
		{0, 1, 0, false},
		{70, 30, 100, true},
		{70, 31, 100, false},
		{100, 0, 100, true},
		{101, 0, 100, false},
		{max, 0, max, true},
		{0, max, max, true},
		{max - 1, 4, 100, false},
		{max - 1, 4, max, false},
		{max, 1, max, false},
	} {
		native := bounds.InBounds(test.offset, test.count, test.size)
		bridge := lean.InBounds(test.offset, test.count, test.size)
		if native != test.want || bridge != test.want {
			t.Errorf("InBounds(%d, %d, %d) Go=%t Lean=%t, want %t",
				test.offset, test.count, test.size, native, bridge, test.want)
		}
	}
}

func TestRemaining(t *testing.T) {
	for _, test := range []struct{ size, used, want uint64 }{
		{100, 70, 30},
		{100, 100, 0},
		{100, 101, 0},
		{0, math.MaxUint64, 0},
		{math.MaxUint64, 0, math.MaxUint64},
	} {
		if got := lean.Remaining(test.size, test.used); got != test.want {
			t.Errorf("Remaining(%d, %d) = %d, want %d", test.size, test.used, got, test.want)
		}
	}
}

func TestTake(t *testing.T) {
	for _, test := range []struct {
		text  string
		limit uint64
		want  string
	}{
		{"", 1, ""},
		{"Hello", 0, ""},
		{"Go🐹 and Lean", 3, "Go🐹"},
		{"λ\x00β字", 3, "λ\x00β"},
		{"café", math.MaxUint64, "café"},
		{"a\xffb", 3, "a\uFFFDb"},
	} {
		if got := lean.Take(test.text, test.limit); got != test.want {
			t.Errorf("Take(%q, %d) = %q, want %q", test.text, test.limit, got, test.want)
		}
	}
}

func TestConcurrentCalls(t *testing.T) {
	var wg sync.WaitGroup
	for worker := 0; worker < 8; worker++ {
		wg.Add(1)
		go func(seed int64) {
			defer wg.Done()
			r := rand.New(rand.NewSource(seed))
			for i := 0; i < 512; i++ {
				offset, count, size := r.Uint64(), r.Uint64(), r.Uint64()
				sum, carry := bits.Add64(offset, count, 0)
				want := carry == 0 && sum <= size
				native := bounds.InBounds(offset, count, size)
				bridge := lean.InBounds(offset, count, size)
				if native != want || bridge != want {
					t.Errorf("InBounds(%d, %d, %d) Go=%t Lean=%t, want %t",
						offset, count, size, native, bridge, want)
					return
				}
			}
		}(int64(worker))
	}
	wg.Wait()
}
