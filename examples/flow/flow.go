// Package flow demonstrates termination, jumps and nonlinear recurrences.
package flow

// GCD runs Euclid's algorithm. Both assignments read the old pair.
func GCD(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// Reduce halves a positive input until only its top bit remains.
func Reduce(n uint32) uint32 {
	for n > 1 {
		n /= 2
	}
	return n
}

// Capped counts until the first of two independent limits.
func Capped(n, limit uint32) uint32 {
	var i uint32
	for i < n && i < limit {
		i++
	}
	return i
}

// RowsDone stops the entire scan when a row has a sixth column.
func RowsDone(rows, columns uint32) uint32 {
	var completed uint32
Outer:
	for range rows {
		for j := range columns {
			if j == 5 {
				break Outer
			}
		}
		completed++
	}
	return completed
}

// OffDiagonal counts rows with no corresponding diagonal cell.
func OffDiagonal(rows, columns uint32) uint32 {
	var count uint32
Outer:
	for i := uint32(0); i < rows; i++ {
		for j := range columns {
			if i == j {
				continue Outer
			}
		}
		count++
	}
	return count
}

// Triple uses a backward jump to repeat and a forward jump to finish.
func Triple(n uint32) uint32 {
	var total uint32
Again:
	if n == 0 {
		goto Done
	}
	total += 3
	n--
	goto Again
Done:
	return total
}

// FirstIf reads the first element only when requested and present.
func FirstIf(xs []uint8, enabled bool) uint8 {
	if !enabled || len(xs) == 0 {
		goto Empty
	}
	return xs[0]
Empty:
	return 0
}

// Fifth sums the fifth powers of the one-based indices.
func Fifth(n uint32) uint32 {
	var total uint32
	for i := range n {
		v := i + 1
		total += v * v * v * v * v
	}
	return total
}

// SquareAgain raises seed to the power 2^n by repeated squaring.
func SquareAgain(n, seed uint32) uint32 {
	x := seed
	for range n {
		x *= x
	}
	return x
}

// Coupled returns the first component after n simultaneous updates.
func Coupled(n, a, b uint32) uint32 {
	x, y := a, b
	for range n {
		x, y = y, x*y+x+1
	}
	return x
}
