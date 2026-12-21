package ldd

import (
	"context"
	"math/big"
)

type miner struct {
	ctx       context.Context
	t         *target
	h         *flowHead
	rows      []observation
	left      int
	seen      map[string]bool
	distances []*expr
	proposals
}

// Traces can reject a candidate but can never establish it. In particular,
// a failed evaluation or an unseen back edge says nothing about termination.
func (m *miner) fits(e *expr, rank bool) bool {
	repeated := false
	for _, row := range m.rows {
		if rank && row.prior == nil {
			continue
		}
		if m.left <= 0 || m.ctx.Err() != nil {
			return false
		}
		d := diagnostic{args: row.args, slots: row.slots, series: m.t.series, left: 1024}
		now := d.eval(e)
		m.left -= 1024 - d.left
		if now == nil {
			return false
		}
		if rank {
			repeated = true
			d.slots = row.prior
			before := d.left
			prev := d.eval(e)
			m.left -= before - d.left
			if prev == nil || prev.Cmp(now) <= 0 {
				return false
			}
		} else if now.Sign() == 0 {
			return false
		}
	}
	return !rank || repeated
}

func (m *miner) fact(e *expr) bool {
	if m.h.custom || len(m.learned) >= 12 || m.left <= 0 || !withinLimit(e) {
		return false
	}
	key := e.lean()
	if m.seen[key] {
		return true
	}
	if !m.fits(e, false) {
		return false
	}
	m.seen[key] = true
	m.learned = append(m.learned, e)
	return true
}

func (m *miner) rank(e *expr) {
	if m.h.fixedRank || len(m.ranks) >= 3 || m.left <= 0 || !withinLimit(e) {
		return
	}
	key := e.lean()
	if !m.seen[key] && m.fits(e, true) {
		m.seen[key] = true
		m.ranks = append(m.ranks, e)
	}
}

func (t *target) propose(ctx context.Context, h *flowHead, rows []observation) proposals {
	m := miner{ctx: ctx, t: t, h: h, rows: rows, left: 500000, seen: map[string]bool{}}
	if len(rows) == 0 {
		return proposals{fixed: h.invariant, ranks: []*expr{h.measure}}
	}
	m.fixed = h.invariant[:h.bounds]
	if h.custom {
		m.fixed = h.invariant
	} else {
		for _, e := range h.invariant[h.bounds:] {
			if m.fits(e, false) {
				m.retained = append(m.retained, e)
				m.seen[e.lean()] = true
			}
		}
	}
	m.rank(h.measure)
	var slots []*expr
	for i, v := range t.flow.slots {
		if v.bits == 0 {
			continue
		}
		slots = append(slots, v)
		m.rank(v)
		if old := t.flow.initial[i]; old.op == "var" {
			m.fact(node("<=", 0, v, old))
			m.fact(node("<=", 0, old, v))
		}
	}
	// Some postconditions, e.g. min(a,b), stay unchanged as their
	// arguments evolve. Other results bound a counter from above.
	current := transform(t.spec, func(x *expr) *expr {
		if x.op == "var" {
			if v := t.flow.vars[t.names[x.index]]; v != nil && v.op == "slot" {
				return v
			}
		}
		return x
	})
	if current != nil && current != t.spec {
		m.fact(node("==", 0, current, t.spec))
	}
	h.body.walk(func(b *transition) {
		if b.result != nil && b.result.op == "slot" && b.result.bits != 0 {
			m.fact(node("<=", 0, b.result, t.spec))
		}
		if b.test != nil && m.left > 0 && ctx.Err() == nil {
			m.compare(b.test)
		}
	})
	// A backward jump can put the guard at the next cutpoint.
	if h.body.to != nil && h.body.to.parent == h {
		h.body.to.body.walk(func(b *transition) {
			if b.test != nil && m.left > 0 && ctx.Err() == nil {
				m.compare(b.test)
			}
		})
	}
	m.combinations(slots)
	if len(m.ranks) == 0 {
		m.ranks = []*expr{h.measure}
	}
	return m.proposals
}

// Include comparisons inside the body: an early exit or labeled continue
// can stop an inner counter at a threshold absent from the loop guard.
func (m *miner) compare(c *expr) {
	if m.left <= 0 || m.ctx.Err() != nil {
		return
	}
	m.left--
	switch c.op {
	case "&&", "||", "!":
		if c.op == "&&" && containsOp(c, "slot") {
			for i, x := range c.args {
				m.fact(node("||", 0, negate(x), c.args[1-i]))
			}
		}
		for _, x := range c.args {
			m.compare(x)
		}
	case "==", "!=", "<", ">", "<=", ">=":
		for i, x := range c.args {
			y := c.args[1-i]
			if x.op == "+" && literal(x.args[1], "1") && x.args[0].op == "slot" {
				// A test after the increment may exit exactly at y.
				x = x.args[0]
				m.fact(node("||", 0, node("==", 0, y, zero(-1)), node("<", 0, x, y)))
			}
			if x.op != "slot" || x.bits == 0 || literal(y, "0") {
				continue
			}
			if !m.fact(node("<=", 0, x, y)) && y.op == "slot" {
				m.fact(node("<=", 0, x, plus(y, num(1, -1))))
			}
			d := node("-", -1, y, x)
			if len(m.distances) < 10 && withinLimit(d) {
				m.distances = append(m.distances, d)
			}
		}
	}
}

func (m *miner) combinations(slots []*expr) {
	// Limit combinatorics independently of the size of the Go state.
	slots = slots[:min(len(slots), 10)]
	for i, x := range slots {
		for j, y := range slots[:i] {
			m.rank(plus(y, x))
			m.balance(y, x)
			for _, z := range slots[:j] {
				sum := plus(plus(z, y), x)
				m.rank(sum)
				m.conserve(sum, zero(-1))
			}
		}
	}
	for i, d := range m.distances {
		m.rank(d)
		for _, v := range slots {
			m.rank(plus(d, v))
		}
		for _, other := range m.distances[:i] {
			m.rank(plus(other, d))
		}
	}
	for _, x := range slots {
		for _, y := range slots {
			if y != x && !m.h.fixedRank && len(m.ranks) < 3 {
				m.weighted(x, y)
			}
		}
	}
}

// For a candidate k*x + y, each sampled drop of x gives a strict
// lower bound on k. Pick the smallest positive integer meeting all of
// them, then test the other edges too. Slots are unsigned Go words.
func (m *miner) weighted(x, y *expr) {
	k := uint64(1)
	for _, row := range m.rows {
		if row.prior == nil {
			continue
		}
		x0, x1 := row.prior[x.index].Uint64(), row.slots[x.index].Uint64()
		y0, y1 := row.prior[y.index].Uint64(), row.slots[y.index].Uint64()
		if y1 >= y0 {
			if x1 >= x0 {
				return
			}
			threshold := (y1 - y0) / (x0 - x1)
			if threshold == ^uint64(0) {
				return
			}
			k = max(k, threshold+1)
		}
	}
	if k > 1 {
		m.rank(plus(times(num(k, -1), x), y))
	}
}

// A joint change (dx,dy) suggests dy*x - dx*y is conserved. Divide the
// coefficients by their gcd and put negative terms on the opposite side
// of the equation to avoid saturated subtraction in Nat.
func (m *miner) balance(x, y *expr) {
	for _, row := range m.rows {
		if row.prior == nil {
			continue
		}
		dx := new(big.Int).Sub(row.slots[x.index], row.prior[x.index])
		dy := new(big.Int).Sub(row.slots[y.index], row.prior[y.index])
		if dx.Sign() == 0 || dy.Sign() == 0 {
			continue
		}
		opposite := dx.Sign() != dy.Sign()
		g := new(big.Int).GCD(nil, nil, dx, dy)
		dx.Abs(dx).Quo(dx, g)
		dy.Abs(dy).Quo(dy, g)
		a, b := times(num(dy.Uint64(), -1), x), times(num(dx.Uint64(), -1), y)
		if opposite {
			a, b = plus(a, b), zero(-1)
		}
		m.conserve(a, b)
		return
	}
}

func (m *miner) conserve(a, b *expr) {
	start := m.t.flow.start
	if start.to != m.h || m.h.custom {
		return
	}
	var entry func(*expr) *expr
	entry = func(x *expr) *expr {
		switch x.op {
		case "slot":
			return start.values[x.index]
		case "+":
			return plus(entry(x.args[0]), entry(x.args[1]))
		case "*":
			return times(entry(x.args[0]), entry(x.args[1]))
		}
		return x
	}
	a0, b0 := entry(a), entry(b)
	if !withinLimit(a0) || !withinLimit(b0) {
		return
	}
	left, right := plus(a, b0), plus(b, a0)
	if m.t.spec.op == "wrap" {
		wrap := func(x *expr) *expr { return &expr{op: "wrap", index: m.t.spec.index, bits: -1, args: []*expr{x}} }
		left, right = wrap(left), wrap(right)
	}
	m.fact(node("==", 0, left, right))
}
