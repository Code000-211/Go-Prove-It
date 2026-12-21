package ldd

// bits is 0 for a proposition, -1 for a natural, or the width of a Go word.
type expr struct {
	op    string
	bits  int
	value string     // decimal literal or Boolean
	index int        // variable, state projection, slice input, or wrap width
	group int        // recurrence shared by projections of the same state
	scope *loopScope // lexical home of a fold, index or previous state
	args  []*expr
}

func withinLimit(e *expr) bool {
	// All projections of a loop reference the same named Lean definition.
	// Charge for each call but expand the common definition only once.
	// Ordinary expressions still count every syntactic occurrence.
	folds := map[int]bool{}
	left := 256
	var visit func(*expr) bool
	visit = func(n *expr) bool {
		left--
		if left < 0 {
			return false
		}
		if n.op == "fold" {
			if folds[n.group] {
				return visit(n.args[0])
			}
			folds[n.group] = true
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
