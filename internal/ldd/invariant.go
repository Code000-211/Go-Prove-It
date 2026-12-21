package ldd

// The synthesizer works on a copy of the transition. Only definitions built
// from the original expressions appear on the implementation side in Lean.
// A proposal that misses wraparound or a dependency must fail its proof.
type synthesis struct {
	summaries [][]*expr
	depth     int
	width     int
	sumBudget *int
}

// Loops are recorded inside out. Within a simultaneous state, solve simple
// counters first, then use their prefix values to sum dependent updates.
func inferInvariants(folds []*expr) [][]*expr {
	summaries := make([][]*expr, len(folds))
	for _, f := range folds {
		n := (len(f.args) - 1) / 2
		state := make([]*expr, n)
		summaries[f.group] = state
		deltas := make([]*expr, n)
		s := synthesis{summaries: summaries, depth: f.depth()}
		var control *loopControl
		if f.scope != nil {
			control = f.scope.control
		}
		steps := make([]*expr, n)
		for i, step := range f.args[n+1:] {
			if control != nil {
				// First solve the unfrozen transitions. The exit proof
				// below checks when each state stops evolving.
				step = step.args[2]
			}
			steps[i] = s.expand(step)
			s.width = step.bits
			if s.width > 0 && steps[i] != nil {
				deltas[i] = s.increment(steps[i], i)
				if v := s.product(steps[i], f.args[1+i], node("prefix", -1), i); v != nil && withinLimit(v) {
					state[i] = &expr{op: "wrap", index: s.width, bits: s.width, args: []*expr{v}}
				}
			}
		}
		if control != nil {
			for _, i := range []int{control.breakIndex, control.returnIndex} {
				if i >= 0 && steps[i] != nil {
					steps[i] = s.counterGuard(steps[i], f, deltas)
				}
			}
			for i, d := range deltas {
				if d != nil && d.op == "if" && containsOp(d.args[0], "prev") {
					if cond := s.counterGuard(d.args[0], f, deltas); cond != nil {
						deltas[i] = node("if", -1, cond, d.args[1], d.args[2])
					}
				}
			}
		}
		for {
			changed := false
			for i, delta := range deltas {
				if delta == nil || state[i] != nil {
					continue
				}
				start := f.args[i+1]
				s.width = start.bits
				delta = s.resolve(delta, state)
				if delta == nil {
					continue
				}
				total := s.sum(delta, node("prefix", -1))
				if total == nil {
					continue
				}
				rhs := &expr{op: "wrap", index: start.bits, bits: start.bits, args: []*expr{plus(start, total)}}
				if withinLimit(rhs) {
					state[i] = rhs
					changed = true
				}
			}
			if !changed {
				break
			}
		}
		if control != nil && !s.scan(f, control, steps, state) {
			s.exits(f, control, steps, state)
		}
	}
	return summaries
}

func literal(x *expr, n string) bool { return x.op == "lit" && x.value == n }
func plus(a, b *expr) *expr {
	if literal(a, "0") {
		return b
	}
	if literal(b, "0") {
		return a
	}
	return node("+", -1, a, b)
}
func times(a, b *expr) *expr {
	if literal(a, "0") || literal(b, "0") {
		return zero(-1)
	}
	if literal(a, "1") {
		return b
	}
	if literal(b, "1") {
		return a
	}
	return node("*", -1, a, b)
}

// Transform expressions without descending into other recurrence definitions.
// A nil result means this candidate is unavailable or too large.
func transform(e *expr, replace func(*expr) *expr) *expr {
	if v := replace(e); v != e {
		return v
	}
	if e.op == "fold" || len(e.args) == 0 {
		return e
	}
	x := *e
	changed := false
	for i, a := range e.args {
		v := transform(a, replace)
		if v == nil {
			return nil
		}
		if v != a {
			if !changed {
				x.args = append([]*expr(nil), e.args...)
				changed = true
			}
			x.args[i] = v
		}
	}
	if !changed {
		return e
	}
	if !withinLimit(&x) {
		return nil
	}
	return &x
}

func atPrefix(e, k *expr) *expr {
	return transform(e, func(x *expr) *expr {
		if x.op == "prefix" {
			return k
		}
		return x
	})
}

func (s synthesis) expand(e *expr) *expr {
	return transform(e, func(x *expr) *expr {
		if x.op != "fold" || x.depth() <= s.depth {
			return x
		}
		inv := s.summaries[x.group][x.index]
		if inv == nil {
			return nil
		}
		value := atPrefix(inv, x.args[0])
		if value == nil {
			return nil
		}
		return s.expand(value)
	})
}

func (s synthesis) resolve(e *expr, state []*expr) *expr {
	return transform(e, func(x *expr) *expr {
		if x.op != "prev" || x.depth() != s.depth {
			return x
		}
		if state[x.index] == nil {
			return nil
		}
		return atPrefix(state[x.index], &expr{op: "iter", bits: -1, scope: x.scope})
	})
}

func (s synthesis) varies(e *expr) bool {
	if e.op == "fold" {
		return false
	}
	if e.op == "iter" || e.op == "prev" {
		return e.depth() == s.depth
	}
	for _, x := range e.args {
		if s.varies(x) {
			return true
		}
	}
	return false
}

// Find a single additive occurrence of the old accumulator. Any further
// self-reference prevents resolve from accepting the candidate.
func (s synthesis) increment(e *expr, i int) *expr {
	switch e.op {
	case "prev":
		if e.depth() == s.depth && e.index == i {
			return zero(-1)
		}
	case "wrap":
		if e.index == s.width {
			return s.increment(e.args[0], i)
		}
	case "+":
		if e.bits != s.width && e.bits != -1 {
			return nil
		}
		a, b := e.args[0], e.args[1]
		if inc := s.increment(a, i); inc != nil {
			return plus(inc, b)
		}
		if inc := s.increment(b, i); inc != nil {
			return plus(a, inc)
		}
	case "if":
		yes, no := s.increment(e.args[1], i), s.increment(e.args[2], i)
		if yes != nil && no != nil {
			return node("if", -1, e.args[0], yes, no)
		}
	}
	return nil
}

// Sum an increment over indices [0,k). The resulting expression is reduced
// modulo the accumulator width. Inner reductions of that width may be
// dropped in sums and products, never in tests or addresses.
func (s synthesis) sum(e, k *expr) *expr {
	// Splitting an interval can revisit a subexpression at two limits.
	// Bound candidate construction independently of the loop trip count.
	if s.sumBudget == nil {
		budget := 2048
		s.sumBudget = &budget
	}
	if *s.sumBudget <= 0 {
		return nil
	}
	*s.sumBudget--
	index := func(x *expr) bool { return x.op == "iter" && x.depth() == s.depth }
	if e.op == "wrap" && e.index == s.width {
		return s.sum(e.args[0], k)
	}
	if index(e) {
		return node("triangle", -1, node("-", -1, k, num(1, -1)))
	}
	if !s.varies(e) {
		return times(k, e)
	}
	switch e.op {
	case "read":
		if index(e.args[0]) {
			return &expr{op: "sum", index: e.index, bits: -1, args: []*expr{k}}
		}
	case "min":
		// The first c rows grow by one cell each. All later rows
		// contribute exactly c cells.
		c, i := e.args[0], e.args[1]
		if index(c) {
			c, i = i, c
		}
		if index(i) && !s.varies(c) {
			last := node("-", -1, node("min", -1, k, c), num(1, -1))
			return plus(node("triangle", -1, last), times(node("-", -1, k, c), c))
		}
	case "+", "*":
		if e.bits != s.width && e.bits != -1 {
			return nil
		}
		a, b := e.args[0], e.args[1]
		if e.op == "*" {
			if s.varies(a) {
				a, b = b, a
			}
			if !s.varies(a) {
				if total := s.sum(b, k); total != nil {
					return times(a, total)
				}
			}
			return s.productSum(e, k)
		}
		if index(a) && literal(b, "1") || index(b) && literal(a, "1") {
			return node("triangle", -1, k)
		}
		x, y := s.sum(a, k), s.sum(b, k)
		if x != nil && y != nil {
			return plus(x, y)
		}
	case "if":
		cond, yes, no := e.args[0], e.args[1], e.args[2]
		if cond.op == "!" {
			return s.sum(node("if", -1, cond.args[0], no, yes), k)
		}
		if !s.varies(cond) {
			a, b := s.sum(yes, k), s.sum(no, k)
			if a != nil && b != nil {
				return node("if", -1, cond, a, b)
			}
		} else if cond.op == "&&" && !s.varies(no) {
			// Separate the row and column conditions before summing.
			a, b := cond.args[0], cond.args[1]
			if s.varies(a) {
				a, b = b, a
			}
			if !s.varies(a) {
				return s.sum(node("if", -1, a, node("if", -1, b, yes, no), no), k)
			}
		} else if total := s.guardedSum(cond, yes, no, k); total != nil {
			return total
		} else if s.depth > 0 && literal(no, "0") {
			// A guard can be implied by element widths. Try the full
			// increment and let Lean check the guard in the actual step.
			return s.sum(yes, k)
		}
	}
	return nil
}
