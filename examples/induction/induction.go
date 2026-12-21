// Package induction demonstrates scalar recurrences with different overflow policies.
// From the repository root, run go run ./cmd/gpi check -spec examples/induction/gpi.json.
package induction

// AddThree adds three per step, starting at seed and wrapping modulo 2^32.
func AddThree(n, seed uint32) uint32 {
	total := seed
	for i := uint32(0); i < n; i++ {
		total += 3
	}
	return total
}

// AddThreeRec uses seed as the base case. Each call consumes stack space.
func AddThreeRec(n, seed uint32) uint32 {
	if n == 0 {
		return seed
	}
	return AddThreeRec(n-1, seed) + 3
}

// Wide accumulates in a type large enough to hold twice any uint32.
func Wide(n uint32) uint64 {
	var result uint64
	for range n {
		result += 2
	}
	return result
}

// WideRec implements the same arithmetic with a recursive step.
func WideRec(n uint32) uint64 {
	if n == 0 {
		return 0
	}
	return WideRec(n-1) + 2
}

// Fixed adds three exactly one thousand times.
func Fixed() uint32 {
	var result uint32
	for range 1000 {
		result += 3
	}
	return result
}

// BoundedRec doubles n. Its contract requires n <= 120 to avoid uint8 overflow.
func BoundedRec(n uint8) uint8 {
	if n == 0 {
		return 0
	}
	return BoundedRec(n-1) + 2
}
