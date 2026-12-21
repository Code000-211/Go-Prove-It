package ldd

// Convert an index comparison to i op c, reversing the comparison when
// the iteration index occurs on the right. All uses are proof proposals.
func (s synthesis) comparison(cond *expr) (string, *expr) {
	if len(cond.args) != 2 {
		return "", nil
	}
	op := cond.op
	switch op {
	case "<", "<=", ">", ">=", "==", "!=":
	default:
		return "", nil
	}
	a, b := cond.args[0], cond.args[1]
	if s.varies(b) {
		a, b = b, a
		switch op {
		case "<":
			op = ">"
		case "<=":
			op = ">="
		case ">":
			op = "<"
		case ">=":
			op = "<="
		}
	}
	if a.op != "iter" || a.depth() != s.depth || s.varies(b) {
		return "", nil
	}
	return op, b
}

func (s synthesis) atIndex(e, i *expr) *expr {
	return transform(e, func(x *expr) *expr {
		if x.op == "iter" && x.depth() == s.depth {
			return i
		}
		return x
	})
}

// Sum a guarded update without unrolling. With a single exceptional
// index, replace just that contribution when the prefix reaches it.
func (s synthesis) guardedSum(cond, yes, no, k *expr) *expr {
	if p := s.parity(cond, yes, no, k); p != nil {
		return p
	}
	op, c := s.comparison(cond)
	if op == "" {
		return nil
	}
	if op == "==" || op == "!=" {
		if op == "!=" {
			yes, no = no, yes
		}
		base := s.sum(no, k)
		add, remove := s.atIndex(yes, c), s.atIndex(no, c)
		if base == nil || add == nil || remove == nil {
			return nil
		}
		changed := base
		if !s.varies(no) {
			changed = times(node("-", -1, k, num(1, -1)), no)
		} else if !literal(remove, "0") {
			changed = node("-", -1, base, remove)
		}
		return selectValue(node("<", 0, c, k), plus(changed, add), base)
	}
	if op == "<=" || op == ">" {
		c = plus(c, num(1, -1))
	}
	if op == ">" || op == ">=" {
		yes, no = no, yes
	}
	limit := node("min", -1, k, c)
	first := s.sum(yes, limit)
	if first == nil {
		return nil
	}
	if !s.varies(no) {
		return plus(first, times(node("-", -1, k, limit), no))
	}
	total, before := s.sum(no, k), s.sum(no, limit)
	if total == nil || before == nil {
		return nil
	}
	return plus(first, node("-", -1, total, before))
}

// A hit is an index together with a condition for its existence. The
// iteration at that index still runs up to the exit statement.
type firstHit struct{ index, enabled *expr }

func (h firstHit) seen(k *expr) *expr {
	return selectValue(h.enabled, node("<", 0, h.index, k), boolean(false))
}
func (h firstHit) clip(k *expr) *expr {
	return selectValue(h.enabled, node("min", -1, k, plus(h.index, num(1, -1))), k)
}

func (s synthesis) first(cond *expr) (firstHit, bool) {
	if !s.varies(cond) {
		return firstHit{zero(-1), cond}, true
	}
	op, c := s.comparison(cond)
	switch op {
	case "==", ">=":
		return firstHit{c, boolean(true)}, true
	case ">":
		return firstHit{plus(c, num(1, -1)), boolean(true)}, true
	case "<", "<=":
		enabled := s.atIndex(cond, zero(-1))
		return firstHit{zero(-1), enabled}, enabled != nil
	case "!=":
		return firstHit{selectValue(node("==", 0, c, zero(-1)), num(1, -1), zero(-1)), boolean(true)}, true
	}
	if cond.op == "!" {
		x := cond.args[0]
		op, c := s.comparison(x)
		if op != "" {
			opp := map[string]string{"<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "=="}
			idx := x.args[0]
			if idx == c {
				idx = x.args[1]
			}
			return s.first(node(opp[op], 0, idx, c))
		}
	}
	if cond.op == "if" {
		a, b, c := cond.args[0], cond.args[1], cond.args[2]
		if literal(c, "false") {
			return s.first(node("&&", 0, a, b))
		}
		if literal(b, "false") {
			return s.first(node("&&", 0, negate(a), c))
		}
		if literal(b, "true") {
			return s.first(node("||", 0, a, c))
		}
		if literal(c, "true") {
			return s.first(node("||", 0, negate(a), b))
		}
	}
	if cond.op == "&&" || cond.op == "||" {
		a, ok := s.first(cond.args[0])
		if !ok {
			return firstHit{}, false
		}
		b, ok := s.first(cond.args[1])
		if !ok {
			return firstHit{}, false
		}
		if cond.op == "&&" {
			// A conjunction with equality can only fire at that index.
			for i, test := range cond.args {
				if op, idx := s.comparison(test); op == "==" {
					enabled := s.atIndex(cond.args[1-i], idx)
					if enabled == nil {
						return firstHit{}, false
					}
					return firstHit{idx, enabled}, true
				}
			}
			idx := node("max", -1, a.index, b.index)
			at := s.atIndex(cond, idx)
			if at != nil {
				return firstHit{idx, at}, true
			}
		} else {
			idx := selectValue(a.enabled, selectValue(b.enabled, node("min", -1, a.index, b.index), a.index), b.index)
			return firstHit{idx, node("||", 0, a.enabled, b.enabled)}, true
		}
	}
	return firstHit{}, false
}

// Compose a running prefix with its first exit. Keep the full Go
// transition (including every guard) on the other side of the theorem.
func (s synthesis) exits(f *expr, c *loopControl, steps, state []*expr) {
	k := node("prefix", -1)
	count := k
	var br, ret firstHit
	for _, index := range []int{c.breakIndex, c.returnIndex} {
		if index < 0 {
			continue
		}
		if steps[index] == nil {
			return
		}
		cond := s.resolve(steps[index], state)
		if cond == nil {
			return
		}
		hit, ok := s.first(cond)
		if !ok {
			return
		}
		if index == c.breakIndex {
			br = hit
		} else {
			ret = hit
		}
		count = hit.clip(count)
		if !withinLimit(count) {
			return
		}
	}
	if c.returnIndex >= 0 {
		i := c.returnIndex
		if steps[i+1] == nil {
			return
		}
		v := s.resolve(steps[i+1], state)
		if v == nil {
			return
		}
		v = s.atIndex(v, ret.index)
		if v == nil {
			return
		}
		seen := ret.seen(k)
		if c.breakIndex >= 0 {
			seen = ret.seen(count)
		}
		state[i] = seen
		state[i+1] = selectValue(seen, v, zero(v.bits))
	}
	if c.breakIndex >= 0 {
		seen := br.seen(k)
		if c.returnIndex >= 0 {
			seen = br.seen(count)
		}
		state[c.breakIndex] = seen
	}
	for i, inv := range state {
		if i == c.breakIndex || i == c.returnIndex || c.returnIndex >= 0 && i == c.returnIndex+1 {
			continue
		}
		if c.returnIndex >= 0 && c.breakIndex < 0 && !literal(ret.enabled, "true") {
			if candidate := s.exitSum(ret, steps[c.returnIndex], steps[i], f.args[1+i], i); candidate != nil && withinLimit(candidate) {
				state[i] = candidate
				continue
			}
		}
		if inv != nil {
			state[i] = atPrefix(inv, count)
		}
	}
}

// A zero-based counter often doubles as the exit test. Try the iteration
// index for its pre-exit value and let the frozen-state induction check it.
func (s synthesis) counterGuard(e *expr, f *expr, deltas []*expr) *expr {
	return transform(e, func(x *expr) *expr {
		if x.op != "prev" || x.depth() != s.depth || !literal(f.args[1+x.index], "0") {
			return x
		}
		d := deltas[x.index]
		if d == nil {
			return x
		}
		if literal(d, "1") || d.op == "if" && (literal(d.args[1], "1") && literal(d.args[2], "0") || literal(d.args[1], "0") && literal(d.args[2], "1")) {
			return &expr{op: "iter", scope: x.scope, bits: x.bits}
		}
		return x
	})
}

// Contributions from even and odd indices in a half-open prefix.
func (s synthesis) parity(cond, yes, no, k *expr) *expr {
	if cond.op != "==" && cond.op != "!=" {
		return nil
	}
	a, b := cond.args[0], cond.args[1]
	if b.op == "%" {
		a, b = b, a
	}
	if a.op != "%" || !literal(a.args[1], "2") || a.args[0].op != "iter" || a.args[0].depth() != s.depth || !literal(b, "0") && !literal(b, "1") {
		return nil
	}
	if (cond.op == "!=") != literal(b, "1") {
		yes, no = no, yes
	}
	odds := node("/", -1, k, num(2, -1))
	evens := node("/", -1, plus(k, num(1, -1)), num(2, -1))
	if !s.varies(yes) && !s.varies(no) {
		return plus(times(evens, yes), times(odds, no))
	}
	if literal(yes, "0") && no.op == "iter" && no.depth() == s.depth {
		return times(odds, odds)
	}
	return nil
}

// When exactly one conditional ends the loop, summarize ordinary steps
// separately from the step at the hit. This keeps inner exits such as
// row == r && column == c from introducing products of nested conditionals
// in the enclosing loop's invariant.
func (s synthesis) exitSum(h firstHit, guard, step, start *expr, field int) *expr {
	if start.bits <= 0 || step == nil {
		return nil
	}
	s.width = start.bits
	d := s.increment(step, field)
	if d == nil || d.op != "if" {
		return nil
	}
	test, onHit, ordinary := d.args[0], d.args[1], d.args[2]
	if test.op == "!" {
		test, onHit, ordinary = test.args[0], ordinary, onHit
	}
	check := test
	if test.op == "if" && literal(test.args[2], "false") {
		check = test.args[0]
	}
	op, at := s.comparison(check)
	sameIndex := at == h.index || at != nil && at.op == "lit" && literal(h.index, at.value)
	if test != guard && !(op == "==" && sameIndex) {
		return nil
	}
	if s.varies(onHit) || s.varies(ordinary) {
		return nil
	}
	k := node("prefix", -1)
	until := plus(times(h.index, ordinary), onHit)
	total := selectValue(h.seen(k), until, times(k, ordinary))
	return &expr{op: "wrap", index: start.bits, bits: start.bits, args: []*expr{plus(start, total)}}
}
