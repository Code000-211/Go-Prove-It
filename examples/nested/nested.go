// Package nested demonstrates automatic invariant inference over Go loops.
// The functions make each iteration visible for verification. Use small
// arguments when running the examples as ordinary Go code.
package nested

// Grid counts every cell. The product of two uint32 inputs fits in uint64.
func Grid(rows, columns uint32) uint64 {
	var cells uint64
	for range rows {
		for range columns {
			cells++
		}
	}
	return cells
}

// Triangle includes the diagonal. The last row contains n cells.
func Triangle(n uint32) uint64 {
	var cells uint64
	for i := range n {
		for j := uint32(0); j <= i; j++ {
			cells++
		}
	}
	return cells
}

// Volume counts a stack of rectangular layers.
func Volume(x, y, z uint16) uint64 {
	var cells uint64
	for range x {
		for range y {
			for range z {
				cells++
			}
		}
	}
	return cells
}

// RowCost charges two units for the first ten columns of each row and
// one thereafter. Both the row subtotal and the result can wrap.
func RowCost(rows, columns uint32) uint32 {
	var total uint32
	for range rows {
		var row uint32
		for j := range columns {
			if j < 10 {
				row += 2
			} else {
				row++
			}
		}
		total += row
	}
	return total
}

// ClippedArea counts the cells inside both rectangles.
func ClippedArea(rows, columns, height, width uint32) uint32 {
	var cells uint32
	for i := range rows {
		for j := range columns {
			if i < height && j < width {
				cells++
			}
		}
	}
	return cells
}

// RunningTotal adds the one-based cell numbers in row-major order.
// The counter and its sum both carry across row boundaries.
func RunningTotal(rows, columns uint32) uint32 {
	var number uint32
	var total uint32
	for range rows {
		for range columns {
			number++
			total += number
		}
	}
	return total
}

// RaggedSize visits rows of different lengths, including empty rows.
func RaggedSize(widths []uint32) uint32 {
	var cells uint32
	for _, width := range widths {
		for range width {
			cells++
		}
	}
	return cells
}
