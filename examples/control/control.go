// Package control exercises loop exits and nonlinear invariants. Its
// contracts apply to all inputs, including zero and machine boundaries.
package control

// CappedSquares stops before adding the first square at or above the
// index limit. The limit can exceed the requested number of steps.
func CappedSquares(n, limit uint32) uint32 {
	var total uint32
	for i := range n {
		if i >= limit {
			break
		}
		total += i * i
	}
	return total
}

// OddSum skips even indices. The first k odd numbers sum to k squared.
func OddSum(n uint32) uint32 {
	var total uint32
	for i := uint32(0); i < n; i++ {
		if i%2 == 0 {
			continue
		}
		total += i
	}
	return total
}

// BeforeKey counts elements before the first match, or all elements if
// the key is absent. The count is reduced to a uint32.
func BeforeKey(xs []uint32, key uint32) uint32 {
	var count uint32
	for _, v := range xs {
		if v == key {
			break
		}
		count++
	}
	return count
}

// Contains reports whether any element equals key.
func Contains(xs []uint32, key uint32) bool {
	for _, v := range xs {
		if v == key {
			return true
		}
	}
	return false
}

// Visit walks a grid in row order and returns a sentinel on reaching
// the marked cell (2, 3). Otherwise it returns the number of cells.
func Visit(rows, columns uint32) uint32 {
	var cells uint32
	for i := range rows {
		for j := range columns {
			if i == 2 && j == 3 {
				return 42
			}
			cells++
		}
	}
	return cells
}

// WeightedSquares multiplies two changing counters after updating both.
func WeightedSquares(n uint32) uint32 {
	var a uint32
	var b uint32
	var total uint32
	for range n {
		a++
		b += 2
		total += a * b
	}
	return total
}

// Power includes the empty product, so Power(0, 0) equals 1.
func Power(n, base uint32) uint32 {
	product := uint32(1)
	for range n {
		product *= base
	}
	return product
}

// Factorial multiplies the one-based indices in order.
func Factorial(n uint32) uint32 {
	product := uint32(1)
	for i := range n {
		product *= i + 1
	}
	return product
}
