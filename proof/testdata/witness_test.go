package bounds

import (
	"math"
	"testing"

	"github.com/Code000-211/Go-Prove-It"
)

// This test runs only in the temporary package with the faulty Go function.
func TestOverflowWitness(t *testing.T) {
	const max = math.MaxUint64
	got := InBounds(max, 1, max)
	want := lean.InBounds(max, 1, max)
	t.Logf("InBounds(MaxUint64, 1, MaxUint64) returned %t in modified Go, %t via Lean", got, want)
	if !got || want {
		t.Fatal("the compiled results differ from the counterexample proven in Lean")
	}
}
