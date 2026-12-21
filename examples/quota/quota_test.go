package quota

import (
	"math"
	"testing"
)

func TestBoundaries(t *testing.T) {
	// Lean confirmed (0, 1) as a counterexample to unguarded subtraction.
	if got := Remaining(0, 1); got != 0 {
		t.Errorf("Remaining(0, 1) = %d, want 0", got)
	}
	if !Admit(true, 7, 3, 10) || Admit(false, 7, 3, 10) || Admit(true, math.MaxUint16, 1, math.MaxUint16) {
		t.Error("admission must require an active account and sufficient capacity")
	}
	if Charge(999) != 2997 || Charge(1000) != 3000 || Charge(math.MaxUint32) != 3000 {
		t.Error("charge must reach the cap without wrapping")
	}
}
