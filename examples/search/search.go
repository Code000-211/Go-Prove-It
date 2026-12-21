// Package search contains loops with no proof hints in their contracts.
package search

// Drain counts both queues. The result wraps even though the number of
// outstanding items is a mathematical natural in the termination proof.
func Drain(a, b uint16) uint16 {
	var total uint16
	for a != 0 || b != 0 {
		if a != 0 {
			a--
		} else {
			b--
		}
		total++
	}
	return total
}

// Batches counts complete groups of seven.
func Batches(n uint32) uint32 {
	var count uint32
	for n >= 7 {
		n -= 7
		count++
	}
	return count
}

// Refill spends a reserve unit to refill the current batch.
func Refill(reserve, left uint32) uint32 {
	for reserve != 0 || left != 0 {
		if left > 0 {
			left--
		} else {
			reserve--
			left = 17
		}
	}
	return reserve + left
}

// Advance finishes the first counter before advancing the second.
func Advance(n, m uint32) uint32 {
	var i, j uint32
	for i < n || j < m {
		if i < n {
			i++
		} else {
			j++
		}
	}
	return i + j
}

// Restart jumps back through the initializer on each incomplete pass.
func Restart(n uint8) uint8 {
	var visits uint8
Again:
	for i := uint8(0); i < 2; i++ {
		if visits < n && i == 0 {
			visits++
			goto Again
		}
	}
	return visits
}
