// Package ldd translates contracts for a restricted Go fragment to Lean.
package ldd

import (
	"context"
	"fmt"
	"slices"
	"strings"
	"time"
)

// Cycle counts transitions between cutpoints in the translated graph.
type Cycle struct {
	Start  int `json:"start"`
	Period int `json:"period"`
}

type Result struct {
	Cycle  *Cycle        `json:"cycle,omitempty"`
	Search *SearchReport `json:"search,omitempty"`
	Contract
	Model      string            `json:"model,omitempty"`
	Line       int               `json:"line,omitempty"`
	SourceHash string            `json:"source_sha256,omitempty"`
	Status     string            `json:"status"`
	Detail     string            `json:"detail,omitempty"`
	Inputs     map[string]string `json:"inputs,omitempty"`
	Got        string            `json:"got,omitempty"`
	Want       string            `json:"want,omitempty"`
}

func prepare(c Contract) (*target, error) {
	name, _, _ := strings.Cut(c.Signature, "(")
	t, err := load(c.File, name)
	if err != nil {
		return nil, err
	}
	if c.Package != t.contract.Package || c.Signature != t.contract.Signature {
		return nil, fmt.Errorf("contract mismatch, found %s.%s", t.contract.Package, t.contract.Signature)
	}
	if !slices.Equal(c.Fields, t.contract.Fields) {
		return nil, fmt.Errorf("contract mismatch for named struct fields, found %q", t.contract.Fields)
	}
	t.contract = c
	if err := t.lower(); err != nil {
		return nil, err
	}
	return t, nil
}

// Proof renders the first proof attempt without invoking Lean.
func Proof(c Contract, id int) (string, error) {
	t, err := prepare(c)
	if err != nil {
		return "", err
	}
	return t.proof(id), nil
}

func Check(ctx context.Context, c Contract, id int, timeout time.Duration) Result {
	return CheckWithSearch(ctx, c, id, timeout, DefaultSearch)
}

func CheckWithSearch(ctx context.Context, c Contract, id int, timeout time.Duration, limit int) Result {
	t, err := prepare(c)
	if err != nil {
		return Result{Contract: c, Status: "unsupported", Detail: err.Error()}
	}
	r := Result{Contract: c, Line: t.line, SourceHash: t.hash}
	t.check(ctx, &r, id, timeout, limit)
	return r
}

// Export selects the same checked certificate as check. If Lean cannot
// establish one, retain the first script for inspection and diagnosis.
func Export(ctx context.Context, c Contract, id int, timeout time.Duration, limit int) (string, error) {
	t, err := prepare(c)
	if err != nil {
		return "", err
	}
	if limit <= 0 || !t.searchable() {
		return t.proof(id), nil
	}
	return t.check(ctx, &Result{Contract: c}, id, timeout, limit), nil
}

func (t *target) check(ctx context.Context, r *Result, id int, timeout time.Duration, limit int) string {
	proof := t.proof(id)
	log, err := runLean(ctx, fmt.Sprintf("gpi%d", id), proof, timeout)
	if err == nil {
		r.Status = "proved"
		switch {
		case t.flow != nil:
			r.Model = "control-flow"
		case t.induction != "" || len(t.folds) > 0:
			r.Model = "induction"
		case t.forked:
			r.Model = "fork-join"
		case len(r.Max) > 0:
			r.Model = "bounded"
		}
		return proof
	}
	r.Status = "unproved"
	r.Detail = err.Error()
	if log == "" {
		return proof
	}
	r.Detail += ": " + strings.SplitN(log, "\n", 2)[0]
	// An induction proof has no finite expression tree to replay.
	if t.induction != "" {
		return proof
	}
	if t.flow != nil {
		r.Detail += " (could not prove the exit value, safety, invariant or strict decrease)"
	}
	restore := t.sampleSlices()
	inputs, got, want := t.findWitness(t.hints(log))
	if inputs == nil {
		restore()
		if limit > 0 && t.searchable() && ctx.Err() == nil {
			if p := t.search(ctx, r, id, timeout, min(limit, MaxSearch), proof); p != "" {
				r.Status, r.Model, r.Detail = "proved", "control-flow", ""
				return p
			}
		}
		return proof
	}
	defer restore()
	if _, err := runLean(ctx, "witness", t.refutation(inputs, got, want), timeout); err != nil {
		r.Detail += " (witness confirmation failed: " + err.Error() + ")"
		return proof
	}
	r.Status, r.Detail = "counterexample", ""
	r.Inputs = map[string]string{}
	for i, v := range inputs {
		r.Inputs[t.names[i]] = v
	}
	if want == undefinedSpec {
		r.Status = "unsupported"
		r.Detail = fmt.Sprintf("expect indexes a slice out of bounds at %v", r.Inputs)
		return proof
	}
	if got == cycleResult {
		r.Cycle = &Cycle{Start: t.flow.witness.steps, Period: t.flow.witness.period}
	}
	r.Got, r.Want = got, want
	return proof
}
