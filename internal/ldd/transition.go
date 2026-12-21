package ldd

import (
	"fmt"
	"slices"
)

// Collapse the acyclic stretches between cutpoints, preserving branch
// order and atomic assignments. The expansion budget is a bound on the
// size of generated code. It never limits the number of execution steps.
func (f *flow) trace(n *instruction, state []*expr, first bool) (*transition, error) {
	if n == nil {
		return nil, fmt.Errorf("control flow falls off the end of the function")
	}
	f.budget--
	if f.budget < 0 {
		return nil, fmt.Errorf("control flow exceeds the symbolic path budget")
	}
	if !first && n.head != nil {
		return &transition{to: n.head, values: state}, nil
	}
	var err error
	eval := func(e *expr) *expr {
		v := transform(e, func(x *expr) *expr {
			if x.op == "slot" {
				return state[x.index]
			}
			return x
		})
		if v == nil || !withinLimit(v) {
			err = fmt.Errorf("control flow expression exceeds 256 nodes")
		}
		return v
	}
	checks := make([]*expr, len(n.checks))
	for i, c := range n.checks {
		checks[i] = eval(c)
	}
	if err != nil {
		return nil, err
	}
	var out *transition
	switch {
	case n.result != nil:
		out = &transition{result: eval(n.result)}
	case n.test != nil && literal(n.test, "true"):
		out, err = f.trace(n.next, state, false)
	case n.test != nil && literal(n.test, "false"):
		out, err = f.trace(n.other, state, false)
	case n.test != nil:
		out = &transition{test: eval(n.test)}
		if err == nil {
			out.yes, err = f.trace(n.next, state, false)
		}
		if err == nil {
			out.no, err = f.trace(n.other, state, false)
		}
	default:
		values := state
		if len(n.writes) > 0 {
			values = slices.Clone(state)
			for _, a := range n.writes {
				values[a.slot] = eval(a.value)
			}
		}
		if err == nil {
			out, err = f.trace(n.next, values, false)
		}
	}
	if err != nil {
		return nil, err
	}
	if n.domain != nil {
		out = &transition{test: eval(n.domain), yes: out, no: &transition{outside: true}}
		if err != nil {
			return nil, err
		}
	}
	for i := len(checks) - 1; i >= 0; i-- {
		c := checks[i]
		out = &transition{test: c, yes: out, no: &transition{}}
	}
	return out, nil
}

func (b *transition) walk(visit func(*transition)) {
	visit(b)
	if b.test != nil {
		b.yes.walk(visit)
		b.no.walk(visit)
	}
}

func (f *flow) expressions(visit func(*expr)) {
	collect := func(b *transition) {
		if b.test != nil {
			visit(b.test)
		}
		if b.result != nil {
			visit(b.result)
		}
		for _, x := range b.values {
			visit(x)
		}
	}
	f.start.walk(collect)
	for _, h := range f.heads {
		h.body.walk(collect)
	}
}

func (t *target) lowerFlow(inputs map[string]*expr) error {
	f := &flow{vars: map[string]*expr{}, labels: map[string]*instruction{}, back: map[string]bool{}, written: map[string]bool{}, budget: 4096}
	t.flow = f
	if err := t.flowVars(inputs); err != nil {
		return err
	}
	start, err := t.flowBlock(t.fn.Body.List, nil, nil)
	if err != nil {
		return err
	}
	if len(f.slots) > 32 || len(f.heads) > 32 {
		return fmt.Errorf("control flow supports up to 32 slots and 32 cutpoints")
	}
	slices.SortFunc(f.heads, func(a, b *flowHead) int { return int(a.pos - b.pos) })
	f.start, err = f.trace(start, f.initial, false)
	if err != nil {
		return err
	}
	for i, h := range f.heads {
		h.id = i
		h.body, err = f.trace(h.node, f.slots, true)
		if err != nil {
			return err
		}
	}
	return nil
}
