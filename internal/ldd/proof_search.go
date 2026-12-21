package ldd

import (
	"context"
	"fmt"
	"math/big"
	"slices"
	"time"
)

const (
	DefaultSearch = 4
	MaxSearch     = 8
)

// Only a complete, acknowledged theorem earns a certificate. Attempts
// counts additional Lean calls, excluding the initial proof and witnesses.
type SearchReport struct {
	Attempts      int        `json:"attempts"`
	Loops         []LoopHint `json:"loops,omitempty"`
	Lexicographic bool       `json:"lexicographic,omitempty"`
}

func (t *target) searchable() bool {
	if t.flow != nil {
		for _, h := range t.flow.heads {
			if !h.custom || !h.fixedRank {
				return true
			}
		}
		return false
	}
	return len(t.folds) != 0 && t.folds[0].scope != nil && !t.forked && len(t.tables) == 0
}

// If a fold proof failed, try total correctness on the very same typed Go
// body. Keep the original inputs, preconditions, expectation and its safety
// checks. Go safety checks are now edges of the graph, including panic.
func (t *target) searchTarget() *target {
	if t.flow != nil {
		return t
	}
	u := *t
	u.folds, u.impl, u.safety = nil, nil, nil
	inputs := make(map[string]*expr)
	for i, name := range t.names {
		inputs[name] = &expr{op: "var", index: i, bits: t.widths[i]}
	}
	if u.lowerFlow(inputs) != nil || len(u.flow.heads) == 0 || u.flowInvariants(inputs) != nil {
		return nil
	}
	return &u
}

// Values returned by diagnostic.eval are immutable. prior holds the
// preceding visit to this head within the same invocation of the loop.
type observation struct {
	args, slots, prior []*big.Int
}

func (t *target) observations(ctx context.Context) [][]observation {
	f := t.flow
	traces := make([][]observation, len(f.heads))
	// Mix small inputs, independent changes and word boundaries. A short
	// prefix suffices to discard many proposals even on very long runs.
	for row := 0; row < 48 && ctx.Err() == nil; row++ {
		args := make([]*big.Int, len(t.widths))
		for i, w := range t.widths {
			hi := uint64(1)<<max(w, 1) - 1
			values := [...]uint64{0, 1, 2, 3, 5, 8, 17, hi, hi - 1}
			k := row
			if row >= len(values) {
				k = (row*(2*i+1) + i + row/len(values)*i) % len(values)
			}
			args[i] = new(big.Int).SetUint64(values[k] & hi)
		}
		d := diagnostic{args: args, left: 2048, series: t.series}
		if allowed, _ := d.holds(t.assumptions); !allowed {
			continue
		}
		last := make([][]*big.Int, len(f.heads))
		count := 0
		d.observe = func(h *flowHead, slots []*big.Int) {
			traces[h.id] = append(traces[h.id], observation{args, slots, last[h.id]})
			// A transition out of a nested loop ends that invocation.
			for i, p := range f.heads {
				if p.parent == h {
					last[i] = nil
				}
			}
			last[h.id] = slots
			count++
			if count >= 24 {
				d.left = 0
			}
		}
		d.execute(f)
		if len(args) == 0 {
			break
		}
	}
	return traces
}

type proposals struct {
	fixed, retained, learned []*expr
	ranks                    []*expr
}

// A goto that restarts a loop initializer introduces an extra cut
// before its test. Try treating that cut as an outer loop for ranking.
// This changes no control-flow edge. Never regroup a supplied measure.
func (f *flow) rankRestarts() {
	for _, h := range f.heads {
		if h.fixedRank {
			return
		}
	}
	for _, h := range f.heads {
		next := h.body.to
		if next == nil || next.id <= h.id || next.parent != h.parent {
			continue
		}
		next.body.walk(func(b *transition) {
			if b.to == h {
				next.parent = h
			}
		})
	}
}

// Combine evidence from traces with the original proof templates. Try
// replacement as well as strengthening: even a plausible original guess
// may be non-inductive. Each attempt rechecks every cut and every path.
func (t *target) search(ctx context.Context, r *Result, id int, timeout time.Duration, limit int, first string) string {
	u := t.searchTarget()
	if u == nil {
		return ""
	}
	ctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	r.Search = &SearchReport{}
	for _, h := range u.flow.heads {
		saved := *h
		defer func() { *h = saved }()
	}
	u.flow.rankRestarts()
	traces := u.observations(ctx)
	sets := make([]proposals, len(u.flow.heads))
	for i, h := range u.flow.heads {
		if ctx.Err() != nil {
			break
		}
		sets[i] = u.propose(ctx, h, traces[i])
	}
	seen := map[string]bool{first: true}
	// Vary both parts early. A local distance and a learned relation
	// can each fit a short prefix yet fail on a later iteration.
	for _, plan := range []struct {
		rank          int
		retain, learn bool
	}{
		{0, true, true}, {0, true, false}, {1, true, true}, {1, true, false},
		{0, false, true}, {0, false, false}, {2, true, true}, {2, true, false},
		{1, false, true}, {1, false, false}, {2, false, true}, {2, false, false},
	} {
		if ctx.Err() != nil || r.Search.Attempts >= limit {
			break
		}
		for i, h := range u.flow.heads {
			s := sets[i]
			h.invariant = slices.Clone(s.fixed)
			if plan.retain {
				h.invariant = append(h.invariant, s.retained...)
			}
			if plan.learn {
				h.invariant = append(h.invariant, s.learned...)
			}
			h.measure = s.ranks[plan.rank%len(s.ranks)]
		}
		proof := u.proof(id)
		if seen[proof] {
			continue
		}
		seen[proof] = true
		r.Search.Attempts++
		log, err := runLean(ctx, fmt.Sprintf("gpi%d", id), proof, timeout)
		if err == nil {
			r.Search.Loops = u.certificate()
			r.Search.Lexicographic = len(u.flow.heads) > 1 && !u.flow.explicitRank
			return proof
		}
		if log == "" {
			r.Detail += " (search stopped: " + err.Error() + ")"
			return ""
		}
	}
	if ctx.Err() != nil {
		r.Detail += " (search stopped: " + ctx.Err().Error() + ")"
	}
	return ""
}
