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
	Cycle *Cycle `json:"cycle,omitempty"`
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

// Proof renders an independently runnable Lean theorem.
func Proof(c Contract, id int) (string, error) {
	t, err := prepare(c)
	if err != nil {
		return "", err
	}
	return t.proof(id), nil
}

func Check(ctx context.Context, c Contract, id int, timeout time.Duration) Result {
	r := Result{Contract: c, Status: "unsupported"}
	t, err := prepare(c)
	if err != nil {
		r.Detail = err.Error()
		return r
	}
	r.Line, r.SourceHash = t.line, t.hash
	log, err := runLean(ctx, fmt.Sprintf("gpi%d", id), t.proof(id), timeout)
	if err == nil {
		r.Status = "proved"
		switch {
		case t.flow != nil:
			r.Model = "control-flow"
		case t.induction != "" || len(t.folds) > 0:
			r.Model = "induction"
		case t.forked:
			r.Model = "fork-join"
		case len(c.Max) > 0:
			r.Model = "bounded"
		}
		return r
	}
	r.Status = "unproved"
	r.Detail = err.Error()
	if log == "" {
		return r
	}
	r.Detail += ": " + strings.SplitN(log, "\n", 2)[0]
	// An induction proof has no finite expression tree to replay.
	if t.induction != "" {
		return r
	}
	if t.flow != nil {
		r.Detail += " (could not prove the exit value, safety, invariant or strict decrease)"
	}
	t.sampleSlices()
	inputs, got, want := t.findWitness(t.hints(log))
	if inputs == nil {
		return r
	}
	if _, err := runLean(ctx, "witness", t.refutation(inputs, got, want), timeout); err != nil {
		r.Detail += " (witness confirmation failed: " + err.Error() + ")"
		return r
	}
	r.Status, r.Detail = "counterexample", ""
	r.Inputs = map[string]string{}
	for i, v := range inputs {
		r.Inputs[t.names[i]] = v
	}
	if want == undefinedSpec {
		r.Status = "unsupported"
		r.Detail = fmt.Sprintf("expect indexes a slice out of bounds at %v", r.Inputs)
		return r
	}
	if got == cycleResult {
		r.Cycle = &Cycle{Start: t.flow.witness.steps, Period: t.flow.witness.period}
	}
	r.Got, r.Want = got, want
	return r
}
