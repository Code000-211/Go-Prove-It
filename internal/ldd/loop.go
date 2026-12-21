package ldd

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

type loopPlan struct {
	index, value *ast.Ident
	bound        *expr
	fixed        string
	slice        string
	body         []ast.Stmt
}

func (t *target) plan(stmt ast.Stmt, vars map[string]*expr) (loopPlan, error) {
	var p loopPlan
	var end ast.Expr
	switch s := stmt.(type) {
	case *ast.ForStmt:
		init, ok := s.Init.(*ast.AssignStmt)
		if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 {
			return p, fmt.Errorf("expected a counted loop starting at zero")
		}
		p.index, _ = init.Lhs[0].(*ast.Ident)
		start, err := t.lowerExpr(init.Rhs[0], vars, t.info)
		if err != nil || p.index == nil || start.op != "lit" || start.value != "0" {
			return p, fmt.Errorf("expected an unsigned or int counter starting at zero")
		}
		cond, ok := ast.Unparen(s.Cond).(*ast.BinaryExpr)
		post, inc := s.Post.(*ast.IncDecStmt)
		if !ok || cond.Op != token.LSS || ident(cond.X) != p.index.Name || !inc || post.Tok != token.INC || ident(post.X) != p.index.Name {
			return p, fmt.Errorf("expected counter < limit and counter++")
		}
		end, p.body = cond.Y, s.Body.List
	case *ast.RangeStmt:
		if s.Key != nil && s.Tok != token.DEFINE {
			return p, fmt.Errorf("range requires fresh variables")
		}
		p.index, _ = s.Key.(*ast.Ident)
		p.value, _ = s.Value.(*ast.Ident)
		end, p.body = s.X, s.Body.List
		if t.sequences[ident(end)] != nil {
			p.slice = ident(end)
		}
	}
	for _, v := range []*ast.Ident{p.index, p.value} {
		if v != nil && v.Name != "_" && !t.fresh(v, vars) {
			return p, fmt.Errorf("expected fresh loop variable %s", v)
		}
	}
	if p.slice != "" {
		p.bound = t.sequences[p.slice].length
		p.fixed = p.slice
	} else {
		var err error
		p.bound, err = t.lowerExpr(end, vars, t.info)
		if err != nil {
			return p, err
		}
		if p.bound.op == "lit" && p.bound.bits > 0 && t.info.Types[end].Value != nil {
			return p, nil
		}
		p.fixed = ident(end)
		if call, ok := ast.Unparen(end).(*ast.CallExpr); ok && ident(call.Fun) == "len" && len(call.Args) == 1 {
			p.fixed = ident(call.Args[0])
		} else if p.fixed == "" || p.bound.op != "var" || t.names[p.bound.index] != p.fixed {
			return p, fmt.Errorf("expected a constant, unsigned parameter or slice length as loop limit")
		}
	}
	return p, nil
}

// Only variables written by the body belong in the fold state. All other
// inputs retain their original meaning, including inside conditional updates.
func loopWrites(body []ast.Stmt, outer map[string]*expr) []string {
	var names []string
	var collect func([]ast.Stmt)
	collect = func(stmts []ast.Stmt) {
		for _, stmt := range stmts {
			var name string
			switch a := stmt.(type) {
			case *ast.IfStmt:
				collect(a.Body.List)
			case *ast.IncDecStmt:
				name = ident(a.X)
			case *ast.AssignStmt:
				if len(a.Lhs) == 1 {
					name = ident(a.Lhs[0])
				}
			}
			if outer[name] != nil {
				names = append(names, name)
			}
		}
	}
	collect(body)
	slices.Sort(names)
	return slices.Compact(names)
}

func (t *target) loop(stmt ast.Stmt, vars map[string]*expr) error {
	p, err := t.plan(stmt, vars)
	if err != nil {
		return err
	}
	// Lower one symbolic step. The previous state is read simultaneously,
	// then assignments update the step environment in Go statement order.
	names := loopWrites(p.body, vars)
	env := maps.Clone(vars)
	args := []*expr{p.bound}
	for i, name := range names {
		args = append(args, vars[name])
		env[name] = &expr{op: "prev", bits: vars[name].bits, index: i}
	}
	idx := node("iter", p.bound.bits)
	if p.index != nil && p.index.Name != "_" {
		env[p.index.Name] = idx
	}
	firstCheck := len(t.safety)
	if p.value != nil && p.value.Name != "_" {
		v, err := t.observe(p.slice, idx, false)
		if err != nil {
			return err
		}
		env[p.value.Name] = v
	}
	if err := t.iteration(p.body, env, vars, p.fixed, nil); err != nil {
		return err
	}
	for _, name := range names {
		args = append(args, env[name])
	}
	if len(names) == 0 {
		// Even a loop without assignments can panic while testing a guard.
		args = append(args, zero(8), node("prev", 8))
	}
	first := &expr{op: "fold", bits: args[1].bits, group: len(t.folds), args: args}
	for i, name := range names {
		if i == 0 {
			vars[name] = first
		} else {
			vars[name] = &expr{op: "fold", bits: args[i+1].bits, group: first.group, index: i, args: args}
		}
	}
	t.folds = append(t.folds, first)
	for i := firstCheck; i < len(t.safety); i++ {
		t.safety[i] = node("allSteps", 0, first, t.safety[i])
	}
	return nil
}

// Apply a guarded update immediately so later statements see the value
// assigned earlier in this iteration. Only pre-existing scalars may change.
func (t *target) iteration(body []ast.Stmt, env, outer map[string]*expr, fixed string, guard *expr) error {
	lower := func(e ast.Expr) (*expr, error) {
		if guard == nil {
			return t.lowerExpr(e, env, t.info)
		}
		return t.under(guard, func() (*expr, error) { return t.lowerExpr(e, env, t.info) })
	}
	for _, s := range body {
		var name, op string
		var rhs ast.Expr
		switch a := s.(type) {
		case *ast.IfStmt:
			if a.Init != nil || a.Else != nil {
				return fmt.Errorf("loop guards require a simple if without else")
			}
			cond, err := lower(a.Cond)
			if err != nil {
				return err
			}
			if guard != nil {
				cond = node("&&", 0, guard, cond)
			}
			if err := t.iteration(a.Body.List, env, outer, fixed, cond); err != nil {
				return err
			}
			continue
		case *ast.IncDecStmt:
			name = ident(a.X)
			op = "+"
			if a.Tok == token.DEC {
				op = "-"
			}
		case *ast.AssignStmt:
			if len(a.Lhs) != 1 || len(a.Rhs) != 1 {
				return fmt.Errorf("expected a single accumulator update")
			}
			name = ident(a.Lhs[0])
			rhs = a.Rhs[0]
			switch a.Tok {
			case token.ASSIGN:
				op = "="
			case token.ADD_ASSIGN:
				op = "+"
			case token.SUB_ASSIGN:
				op = "-"
			default:
				return fmt.Errorf("unsupported loop assignment %s", a.Tok)
			}
		default:
			return fmt.Errorf("unsupported loop statement %T", s)
		}
		if outer[name] == nil || name == fixed {
			return fmt.Errorf("expected writable scalar accumulator, got %q", name)
		}
		old := env[name]
		v := num(1, old.bits)
		if rhs != nil {
			var err error
			v, err = lower(rhs)
			if err != nil {
				return err
			}
		}
		// Addition/subtraction of a guarded delta keeps common sums linear.
		if op == "=" && (v.op == "+" || v.op == "-") && v.args[0] == old {
			op, v = v.op, v.args[1]
		}
		if op == "=" {
			if guard != nil {
				v = node("if", old.bits, guard, v, old)
			}
		} else {
			if guard != nil {
				v = node("if", old.bits, guard, v, zero(old.bits))
			}
			v = node(op, old.bits, old, v)
		}
		if !withinLimit(v) {
			return fmt.Errorf("loop expansion exceeds 256 nodes")
		}
		env[name] = v
	}
	return nil
}
