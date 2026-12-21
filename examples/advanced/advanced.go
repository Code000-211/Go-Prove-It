// Package advanced demonstrates induction, domain restrictions and read-only inputs.
// From the repository root, run go run ./cmd/gpi check -spec examples/advanced/gpi.json.
package advanced

// Sum accumulates all elements modulo 2^32.
func Sum(xs []uint32) uint32 {
	var result uint32
	for _, x := range xs {
		result += x
	}
	return result
}

// SumRec computes the same sum recursively. Each step uses stack space.
func SumRec(xs []uint32) uint32 {
	if len(xs) == 0 {
		return 0
	}
	return xs[0] + SumRec(xs[1:])
}

// Double counts two units per step. The example contract covers n <= 4.
func Double(n uint32) uint32 {
	var result uint32
	for i := uint32(0); i < n; i++ {
		result += uint32(2)
	}
	return result
}

// DoubleRec uses the same input domain and a recursive induction step.
func DoubleRec(n uint32) uint32 {
	if n == 0 {
		return 0
	}
	return DoubleRec(n-1) + 2
}

// FirstOrZero handles both nil and empty slices before reading the first element.
func FirstOrZero(xs []uint16) uint16 {
	if len(xs) == 0 {
		return 0
	}
	return xs[0]
}

// Lookup preserves an explicit zero and uses fallback only for missing keys.
func Lookup(m map[uint8]uint16, key uint8, fallback uint16) uint16 {
	value, ok := m[key]
	if ok {
		return value
	}
	return fallback
}

// Window defines a half-open interval with an enable switch.
type Window struct {
	Enabled    bool
	Start, End uint32
}

// Contains checks whether position is in an enabled window.
func Contains(w Window, position uint32) bool {
	return w.Enabled && w.Start <= position && position < w.End
}

// ParallelMax joins two independent workers, each sending exactly once.
func ParallelMax(a, b, c, d uint32) uint32 {
	left := make(chan uint32)
	right := make(chan uint32, 1)
	go func() { left <- max(a, b) }()
	go func() { right <- max(c, d) }()
	return max(<-left, <-right)
}
