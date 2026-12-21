package ldd

import (
	"fmt"
	"go/ast"
	"go/parser"
	"strconv"
	"strings"
)

// Recurrence gives an independent mathematical specification for a vector
// of natural numbers. The step computes every component simultaneously.
type Recurrence struct {
	Base []string `json:"base"`
	Step []string `json:"step"`
}

type series struct {
	base, step  []*expr
	parsingStep bool
}

// Use the same restricted parser as expect. No source text, identifiers or
// tactics from the contract are interpolated into a theorem.
func (t *target) mathExpression(src string, vars map[string]*expr) (*expr, error) {
	if strings.Contains(src, "//") || strings.Contains(src, "/*") {
		return nil, fmt.Errorf("comments are not allowed in proof expressions")
	}
	e, err := parser.ParseExpr(src)
	if err != nil {
		return nil, err
	}
	before := len(t.specSafety)
	x, err := t.lowerExpr(e, vars, nil)
	if err != nil {
		return nil, err
	}
	if len(t.specSafety) != before {
		return nil, fmt.Errorf("indexed reads are unsupported in recurrence definitions and loop hints")
	}
	if !withinLimit(x) {
		return nil, fmt.Errorf("proof expression exceeds 256 nodes")
	}
	return x, nil
}

func (t *target) lowerSeries(vars map[string]*expr) error {
	c := t.contract.Recurrence
	if c == nil {
		return nil
	}
	if len(c.Base) == 0 || len(c.Base) > 32 || len(c.Base) != len(c.Step) {
		return fmt.Errorf("recurrence requires equally sized base and step arrays of 1 to 32 components")
	}
	ref := &series{}
	t.series = ref
	for j, list := range [][]string{c.Base, c.Step} {
		ref.parsingStep = j == 1
		for i, src := range list {
			v, err := t.mathExpression(src, vars)
			if err != nil {
				return fmt.Errorf("invalid recurrence component %d: %w", i, err)
			}
			if v.bits == 0 {
				return fmt.Errorf("recurrence components must be natural numbers")
			}
			if j == 0 {
				ref.base = append(ref.base, v)
			} else {
				ref.step = append(ref.step, v)
			}
		}
	}
	ref.parsingStep = false
	return nil
}

func (t *target) seriesCall(name string, args []ast.Expr, vars map[string]*expr) (*expr, error) {
	ref := t.series
	if ref == nil {
		return nil, fmt.Errorf("%s requires a recurrence", name)
	}
	n := len(ref.base)
	if ref.parsingStep && name == "index" && len(args) == 0 {
		return node("refIndex", -1), nil
	}
	previous := ref.parsingStep && name == "prev" && len(args) == 1
	complete := name == "term" && len(args) == 2 && len(ref.step) == n && n > 0
	if previous || complete {
		lit, ok := args[len(args)-1].(*ast.BasicLit)
		if !ok {
			return nil, fmt.Errorf("expected a decimal component number")
		}
		i, err := strconv.Atoi(lit.Value)
		if err != nil || i < 0 || i >= n || strconv.Itoa(i) != lit.Value {
			return nil, fmt.Errorf("invalid recurrence component %s", lit.Value)
		}
		if name == "prev" {
			return &expr{op: "refValue", bits: -1, index: i, group: n}, nil
		}
		count, err := t.lowerExpr(args[0], vars, nil)
		if err != nil {
			return nil, err
		}
		if count.bits == 0 || containsOp(count, "term") {
			return nil, fmt.Errorf("term needs a natural index without nested terms")
		}
		return seriesTerm(count, i, n), nil
	}
	return nil, fmt.Errorf("invalid use of %s in recurrence", name)
}

func seriesTerm(count *expr, i, n int) *expr {
	return &expr{op: "term", bits: -1, index: i, group: n, args: []*expr{count}}
}

func (r leanModel) defineSeries(out *strings.Builder, s *series) {
	if s == nil {
		return
	}
	fmt.Fprintf(out, "def %s_ref%s : Nat → %s\n", r.prefix, r.parameters, stateType(len(s.base)))
	fmt.Fprintf(out, "  | 0 => %s\n  | _k + 1 =>\n    let _old := %s_ref%s _k\n    %s\n\n", r.state(s.base), r.prefix, r.inputs, r.state(s.step))
}
