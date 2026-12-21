package ldd

import (
	"fmt"
	"maps"
	"slices"
)

// Hints are obligations. They never restrict the input domain or modify the
// step function. At selects a Go label or a one-based cut number (#1, ...).
type LoopHint struct {
	At        string `json:"at"`
	Invariant string `json:"invariant,omitempty"`
	Decreases string `json:"decreases,omitempty"`
}

func (t *target) flowInvariants(inputs map[string]*expr) error {
	f := t.flow
	hints := make(map[*flowHead]LoopHint)
	for _, c := range t.contract.Loops {
		var head *flowHead
		for i, h := range f.heads {
			if c.At != "" && (c.At == h.label || c.At == fmt.Sprintf("#%d", i+1)) {
				if head != nil {
					return fmt.Errorf("ambiguous loop label %q, use a cut number", c.At)
				}
				head = h
			}
		}
		if head == nil {
			return fmt.Errorf("unknown loop or backward label %q", c.At)
		}
		if _, ok := hints[head]; ok || c.Invariant == "" && c.Decreases == "" {
			return fmt.Errorf("duplicate or empty loop hint at %q", c.At)
		}
		hints[head] = c
	}
	// Supplying all measures allows one global ranking function even
	// when jump edges cross the lexical loop tree.
	f.explicitRank = len(hints) == len(f.heads)
	for _, c := range hints {
		f.explicitRank = f.explicitRank && c.Decreases != ""
	}
	vars := maps.Clone(inputs)
	var bounds []*expr
	for i, v := range f.slots {
		x := *v
		if x.bits != 0 {
			x.bits = -1
			bounds = append(bounds, node("<", 0, v, node("pow", -1, num(2, -1), num(uint64(v.bits), -1))))
		}
		vars[f.names[i]] = &x
	}
	// A detached cycle (for instance after an unconditional goto) has no
	// incoming path. False is still a proposal that Lean must establish.
	reachable := map[*flowHead]bool{}
	var mark func(*transition)
	mark = func(b *transition) {
		if b.to != nil && !reachable[b.to] {
			reachable[b.to] = true
			b.to.body.walk(mark)
		}
	}
	f.start.walk(mark)
	for _, h := range f.heads {
		c := hints[h]
		h.custom = c.Invariant != ""
		h.fixedRank = c.Decreases != ""
		h.bounds = len(bounds)
		h.invariant = slices.Clone(bounds)
		if !reachable[h] {
			h.invariant = append(h.invariant, boolean(false))
		}
		f.infer(h, t.spec, t.series, c.Invariant == "")
		t.hint = h
		if c.Invariant != "" {
			inv, err := t.mathExpression(c.Invariant, vars)
			if err != nil {
				return fmt.Errorf("invariant at %s: %w", c.At, err)
			}
			if inv.bits != 0 {
				return fmt.Errorf("expected a Boolean invariant at %s", c.At)
			}
			h.invariant = append(h.invariant, inv)
		}
		if c.Decreases != "" {
			m, err := t.mathExpression(c.Decreases, vars)
			if err != nil {
				return fmt.Errorf("decreases at %s: %w", c.At, err)
			}
			if m.bits == 0 {
				return fmt.Errorf("expected a natural measure at %s", c.At)
			}
			h.measure = m
		}
		t.hint = nil
		if h.measure == nil {
			h.measure = zero(-1)
		}
		for _, x := range h.invariant {
			if !withinLimit(x) {
				return fmt.Errorf("flow invariant exceeds 256 nodes")
			}
		}
	}
	return nil
}

// Gather updates on edges back to this head, including a continue from a
// deeper loop. These are pattern hints only. Lean checks every path.
func (f *flow) updates(h *flowHead) []*expr {
	updates := make([]*expr, len(f.slots))
	for _, src := range f.heads {
		if src.id < h.id {
			continue
		}
		src.body.walk(func(b *transition) {
			if b.to != h {
				return
			}
			for i, x := range b.values {
				if x != f.slots[i] && updates[i] == nil {
					updates[i] = x
				}
			}
		})
	}
	return updates
}

func (h *flowHead) test() *expr {
	if h.condition != nil && !literal(h.condition, "true") {
		return h.condition
	}
	// A for {} or a goto may test its guard in the body.
	b := h.body
	if b.test == nil {
		return nil
	}
	jumps := func(x *transition) bool {
		found := false
		x.walk(func(y *transition) { found = found || y.to != nil })
		return found
	}
	if !jumps(b.yes) && jumps(b.no) {
		return negate(b.test)
	}
	return b.test
}

// Pick a distance to the guard boundary. A candidate that could wrap,
// stall, or be bypassed by a jump cannot justify a successful proof.
func progressTest(c *expr, updates []*expr) (index, limit *expr, up bool) {
	if c == nil {
		return
	}
	if c.op == "&&" || c.op == "||" {
		if x, y, u := progressTest(c.args[0], updates); x != nil {
			return x, y, u
		}
		return progressTest(c.args[1], updates)
	}
	op := c.op
	if op == "!" {
		c = c.args[0]
		op = map[string]string{"<": ">=", "<=": ">", ">": "<=", ">=": "<", "!=": "==", "==": "!="}[c.op]
	}
	if op != "<" && op != "<=" && op != ">" && op != ">=" && op != "!=" {
		return
	}
	for i, v := range c.args {
		if v.op != "slot" || v.bits == 0 {
			continue
		}
		next := updates[v.index]
		if next == nil {
			continue
		}
		up = (op == "<" || op == "<=") == (i == 0)
		if op == "!=" {
			up = next.op == "+"
		}
		return v, c.args[1-i], up
	}
	return
}

func (f *flow) infer(h *flowHead, spec *expr, ref *series, auto bool) {
	updates := f.updates(h)
	idx, end, up := progressTest(h.test(), updates)
	if idx == nil && h.index != nil {
		idx, end, up = h.index, h.condition.args[1], true
	}
	if idx == nil {
		for i, x := range updates {
			if x != nil && (x.op == "-" || x.op == "/") {
				idx, end = f.slots[i], zero(-1)
				break
			}
		}
	}
	if idx != nil {
		h.index = idx
		if up {
			h.measure = node("-", -1, end, idx)
		} else {
			h.measure = idx
		}
	}
	if !auto {
		return
	}
	add := func(e *expr) {
		if e != nil {
			h.invariant = append(h.invariant, e)
		}
	}
	if h.parent != nil {
		for _, v := range h.parent.invariant {
			if !slices.Contains(h.invariant, v) {
				add(v)
			}
		}
		add(h.parent.condition)
	}
	if idx == nil {
		return
	}
	if spec.op == "gcd" && spec.args[0].op == "var" && spec.args[1].op == "var" {
		// The mutable arguments of Euclid's algorithm retain their gcd.
		a, b := spec.args[0], spec.args[1]
		var left, right *expr
		for i, x := range f.initial {
			if x.op != "var" {
				continue
			}
			if x.index == a.index {
				left = f.slots[i]
			}
			if x.index == b.index {
				right = f.slots[i]
			}
		}
		if left != nil && right != nil {
			add(node("==", 0, node("gcd", -1, left, right), spec))
			return
		}
	}
	if up {
		x := updates[idx.index]
		if x == nil || x.op == "+" && literal(x.args[1], "1") {
			add(node("<=", 0, idx, end))
		}
	}
	f.inferExits(h, idx, end, up)
	// Infer a prefix by specializing the mathematical result to the
	// number of completed steps. For a countdown the initial input is
	// distinct from the current value in its mutable slot.
	count, k := end, idx
	if !up {
		count = f.initial[idx.index]
		if f.start.to == h {
			count = f.start.values[idx.index]
		}
		if count.op == "var" {
			add(node("<=", 0, idx, count))
			k = node("-", -1, count, idx)
		}
	}
	if h.parent != nil {
		return
	}
	if ref != nil {
		j := 0
		for i, x := range updates {
			if x == nil || i == idx.index || j >= len(ref.base) {
				continue
			}
			add(node("==", 0, f.slots[i], seriesTerm(k, j, len(ref.base))))
			j++
		}
		return
	}
	var result *expr
	h.body.walk(func(b *transition) {
		if x := b.result; x != nil && x.op == "slot" && x.index != idx.index && updates[x.index] != nil {
			result = x
		}
	})
	if result == nil {
		return
	}
	if count.op != "var" {
		// When the trip limit is constant, a simple counter can still
		// track the number of completed steps.
		x := updates[result.index]
		if x.op == "+" && x.args[0] == result && literal(x.args[1], "1") && f.start.to == h && literal(f.start.values[result.index], "0") {
			add(node("==", 0, result, k))
		}
		return
	}
	uses := false
	value := transform(spec, func(x *expr) *expr {
		if x.op == "var" && x.index == count.index {
			uses = true
			return k
		}
		return x
	})
	if value != nil && uses {
		add(node("==", 0, result, value))
	}
}

// A unit counter cannot cross a threshold that always exits the current
// loop. For a nested break that leaves both loops, progress of the outer
// counter also implies that no earlier row reached the threshold.
func (f *flow) inferExits(h *flowHead, idx, end *expr, up bool) {
	add := func(e *expr) { h.invariant = append(h.invariant, e) }
	if h.condition != nil && h.condition.op == "&&" && up {
		for _, c := range h.condition.args {
			if c.op == "<" && c.args[0] == idx && c.args[1] != end {
				add(node("<=", 0, idx, c.args[1]))
			}
		}
	}
	b := h.body
	if b.test == nil || b.test != h.condition {
		return
	}
	b = b.yes
	if b.test == nil || b.yes.to == h || b.yes.test != nil || b.yes.result == nil && b.yes.to == nil {
		return
	}
	c := b.test
	if !containsOp(c, "slot") && f.start.to == h {
		add(node("||", 0, negate(c), node("==", 0, idx, f.start.values[idx.index])))
	}
	if !up || (c.op != "==" && c.op != ">=" && c.op != ">") || c.args[0] != idx || containsOp(c.args[1], "slot") {
		return
	}
	cap := c.args[1]
	if c.op == ">" {
		cap = plus(cap, num(1, -1))
	}
	add(node("<=", 0, idx, cap))
	p := h.parent
	if b.yes.result != nil && p != nil && p.index != nil && f.start.to == p && !containsOp(end, "slot") && !p.custom {
		guard := node("||", 0, node("<=", 0, end, cap), node("==", 0, p.index, f.start.values[p.index.index]))
		p.invariant = append(p.invariant, guard)
		add(guard)
	}
}
