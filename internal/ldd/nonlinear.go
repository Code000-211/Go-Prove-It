package ldd

// Remove reductions only while proposing sums and products at the same
// width. Every typed operation remains in the translated transition.
func (s synthesis) unwrap(x *expr) *expr {
	for x.op == "wrap" && x.index == s.width {
		x = x.args[0]
	}
	return x
}

func (s synthesis) successor(x *expr) bool {
	x = s.unwrap(x)
	if x.op != "+" || x.bits != s.width && x.bits != -1 {
		return false
	}
	a, b := s.unwrap(x.args[0]), s.unwrap(x.args[1])
	if literal(a, "1") {
		a, b = b, a
	}
	return a.op == "iter" && a.depth() == s.depth && literal(b, "1")
}

// An accumulator multiplied by a fixed factor grows geometrically.
// Multiplication by the one-based iteration index gives a factorial.
func (s synthesis) product(step, start, k *expr, i int) *expr {
	if step.op != "*" || step.bits != s.width {
		return nil
	}
	a, b := step.args[0], step.args[1]
	if b.op == "prev" && b.index == i && b.depth() == s.depth {
		a, b = b, a
	}
	if a.op != "prev" || a.index != i || a.depth() != s.depth {
		return nil
	}
	switch {
	case !s.varies(b):
		return times(start, node("pow", -1, b, k))
	case s.successor(b):
		return times(start, node("factorial", -1, k))
	}
	return nil
}

// Coefficients in the current index. Other inputs, including outer
// indices, act as constants. Grow the coefficient list with the expression
// rather than fixing the maximum degree.
type polynomial []*expr

func (s synthesis) polynomial(e *expr) (polynomial, bool) {
	e = s.unwrap(e)
	if !s.varies(e) {
		return polynomial{e}, true
	}
	if e.op == "iter" {
		return polynomial{nil, num(1, -1)}, true
	}
	if (e.op != "+" && e.op != "*") || e.bits != s.width && e.bits != -1 {
		return polynomial{}, false
	}
	a, ok := s.polynomial(e.args[0])
	if !ok {
		return polynomial{}, false
	}
	b, ok := s.polynomial(e.args[1])
	if !ok {
		return polynomial{}, false
	}
	size := len(a) + len(b) - 1
	if e.op == "+" {
		size = max(len(a), len(b))
	}
	out := make(polynomial, size)
	add := func(i int, x *expr) bool {
		if out[i] != nil {
			x = plus(out[i], x)
		}
		if !withinLimit(x) {
			return false
		}
		out[i] = x
		return true
	}
	if e.op == "+" {
		copy(out, a)
		for j, y := range b {
			if y != nil && !add(j, y) {
				return nil, false
			}
		}
		return out, true
	}
	for i, x := range a {
		if x != nil {
			for j, y := range b {
				if y != nil && !add(i+j, times(x, y)) {
					return polynomial{}, false
				}
			}
		}
	}
	return out, true
}

func (s synthesis) productSum(e, k *expr) *expr {
	a, b := e.args[0], e.args[1]
	if x, y := s.stride(a), s.stride(b); x != nil && y != nil {
		return times(times(x, y), node("sumSquares", -1, k))
	}
	if b.op == "*" {
		a, b = b, a
	}
	if a.op == "*" && s.successor(a.args[0]) && s.successor(a.args[1]) && s.successor(b) {
		return node("sumCubes", -1, k)
	}
	if d := s.successorPower(e); d > 3 {
		return node("sumPowers", -1, k, num(uint64(d), -1))
	}
	p, ok := s.polynomial(e)
	if !ok {
		return nil
	}
	last := node("-", -1, k, num(1, -1))
	totals := [4]*expr{k, node("triangle", -1, last), node("sumSquares", -1, last), node("sumCubes", -1, last)}
	sum := zero(-1)
	for i, coeff := range p {
		if coeff != nil {
			var total *expr
			if i < len(totals) {
				total = totals[i]
			} else {
				total = node("sumPowers", -1, last, num(uint64(i), -1))
			}
			sum = plus(sum, times(coeff, total))
		}
	}
	return sum
}

// Recognize a * (i+1) after resolving a counter with a constant stride.
func (s synthesis) stride(x *expr) *expr {
	if s.successor(x) {
		return num(1, -1)
	}
	x = s.unwrap(x)
	if x.op != "+" {
		return nil
	}
	a, b := s.unwrap(x.args[0]), x.args[1]
	if a.op != "*" || b.op != "lit" {
		return nil
	}
	i, c := a.args[0], a.args[1]
	if i.op == "lit" {
		i, c = c, i
	}
	if i.op == "iter" && i.depth() == s.depth && literal(c, b.value) {
		return b
	}
	return nil
}

// A product of arbitrarily many one-based indices needs just one term.
func (s synthesis) successorPower(e *expr) int {
	if s.successor(e) {
		return 1
	}
	x := s.unwrap(e)
	if x.op == "*" && (x.bits == s.width || x.bits == -1) {
		a, b := s.successorPower(x.args[0]), s.successorPower(x.args[1])
		if a > 0 && b > 0 {
			return a + b
		}
	}
	return 0
}

const powerSumProof = `
def GPI_powers (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => GPI_powers d k + (k+1)^d

theorem GPI_powerPrev (k d : Nat) (hd : 0 < d) :
    GPI_powers d (k+1-1) = GPI_powers d (k-1) + k^d := by
  cases k with
  | zero =>
    rw [Nat.zero_pow hd]
    all_goals rfl
  | succ k => simp only [Nat.add_sub_cancel, GPI_powers]

`
