package ldd

// bits is 0 for a proposition, -1 for a natural, or the width of a Go word.
type expr struct {
	op    string
	bits  int
	value string // decimal literal or Boolean
	index int    // parameter position, or word width for wrap
	args  []*expr
}

func withinLimit(e *expr) bool {
	left := 256
	var visit func(*expr) bool
	visit = func(n *expr) bool {
		left--
		if left < 0 {
			return false
		}
		for _, a := range n.args {
			if !visit(a) {
				return false
			}
		}
		return true
	}
	return visit(e)
}
