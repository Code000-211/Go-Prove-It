package ldd

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// Every reference to a counter or a previous state carries the scope that
// binds it. A nested call can therefore distinguish i from j and the state
// at the start of the row from the state at the start of the column.
type loopScope struct {
	control      *loopControl
	parent       *loopScope
	depth, arity int
	fixed        []string
	index, value *ast.Ident
}

func (e *expr) depth() int {
	if e.scope == nil {
		return 0
	}
	return e.scope.depth
}

func (s *loopScope) protected(name string) bool {
	for ; s != nil; s = s.parent {
		if slices.Contains(s.fixed, name) || s.index != nil && name == s.index.Name || s.value != nil && name == s.value.Name {
			return true
		}
	}
	return false
}

type loopPlan struct {
	index, value *ast.Ident
	bound        *expr
	fixed        []string
	slice        string
	body         []ast.Stmt
}

func (t *target) plan(stmt ast.Stmt, vars map[string]*expr) (loopPlan, error) {
	var p loopPlan
	var end ast.Expr
	inclusive := false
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
		if !ok || (cond.Op != token.LSS && cond.Op != token.LEQ) || ident(cond.X) != p.index.Name || !inc || post.Tok != token.INC || ident(post.X) != p.index.Name {
			return p, fmt.Errorf("expected counter < limit and counter++")
		}
		end, p.body = cond.Y, s.Body.List
		inclusive = cond.Op == token.LEQ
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
	// An enclosing counter is strictly smaller than its type maximum.
	// Thus j <= i and j < i+1 terminate even for a full-width outer bound.
	// For ordinary parameters <= could wrap and run forever.
	endpoint := end
	if sum, ok := ast.Unparen(end).(*ast.BinaryExpr); ok && sum.Op == token.ADD && foldInt(sum.Y, "1") && !inclusive && t.info.Types[end].Value == nil {
		endpoint = sum.X
		inclusive = true
	}
	if inclusive {
		p.fixed = []string{ident(endpoint)}
		i := vars[p.fixed[0]]
		if i == nil || i.op != "iter" {
			return p, fmt.Errorf("inclusive limit requires an enclosing loop index")
		}
		p.bound = node("+", i.bits, i, num(1, i.bits))
		return p, nil
	}
	if p.slice != "" {
		p.bound = t.sequences[p.slice].length
		return p, nil
	}
	var err error
	p.bound, err = t.lowerExpr(end, vars, t.info)
	if err != nil {
		return p, err
	}
	var stable bool
	p.fixed, stable = t.stableLimit(end, p.bound)
	if !stable {
		return p, fmt.Errorf("expected a constant, unsigned input, slice length or stable inner loop limit")
	}
	return p, nil
}

// A counted loop evaluates its condition at every step. Record all names
// that must stay fixed for a symbolic trip count to be valid. A slice is
// immutable in this fragment, but an index into it must also be stable.
func (t *target) stableLimit(end ast.Expr, bound *expr) ([]string, bool) {
	if bound.op == "lit" && bound.bits > 0 && t.info.Types[end].Value != nil {
		return nil, true
	}
	switch x := ast.Unparen(end).(type) {
	case *ast.Ident:
		input := bound.op == "var" && t.names[bound.index] == x.Name
		enclosing := t.scope != nil && (bound.op == "iter" || bound.op == "read")
		return []string{x.Name}, input || enclosing
	case *ast.IndexExpr:
		if t.scope != nil && bound.op == "read" && bound.args[0].op == "iter" {
			return []string{ident(x.Index)}, true
		}
	case *ast.CallExpr:
		if ident(x.Fun) == "len" {
			return nil, true
		}
		if t.scope != nil && bound.op == "min" {
			a, left := t.stableLimit(x.Args[0], bound.args[0])
			b, right := t.stableLimit(x.Args[1], bound.args[1])
			return append(a, b...), left && right
		}
	}
	return nil, false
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
			case *ast.ForStmt:
				collect(a.Body.List)
			case *ast.RangeStmt:
				collect(a.Body.List)
			case *ast.IfStmt:
				collect(a.Body.List)
				if other, ok := a.Else.(*ast.BlockStmt); ok {
					collect(other.List)
				} else if nested, ok := a.Else.(*ast.IfStmt); ok {
					collect([]ast.Stmt{nested})
				}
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
	scope := &loopScope{parent: t.scope, control: controlFields(p.body, len(names)), fixed: p.fixed, index: p.index, value: p.value}
	if scope.parent != nil {
		scope.depth = scope.parent.depth + 1
	}
	t.scope = scope
	defer func() { t.scope = scope.parent }()
	env := maps.Clone(vars)
	args := []*expr{p.bound}
	for i, name := range names {
		args = append(args, vars[name])
		env[name] = scope.prior(i, vars[name].bits)
	}
	args = scope.startControl(args, t.result)
	scope.arity = max(1, len(args)-1)
	env[running], env[broken], env[returned], env[resultValue] = boolean(true), boolean(false), boolean(false), zero(t.result)
	idx := &expr{op: "iter", bits: p.bound.bits, scope: scope}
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
	if scope.control != nil {
		_, err = t.under(negate(scope.control.stopped), func() (*expr, error) { return nil, t.iteration(p.body, env) })
	} else {
		err = t.iteration(p.body, env)
	}
	if err != nil {
		return err
	}
	for _, name := range names {
		args = append(args, env[name])
	}
	args = scope.finishControl(args, env)
	if len(args) == 1 {
		// Even a loop without assignments can panic while testing a guard.
		args = append(args, zero(8), &expr{op: "prev", bits: 8, scope: scope})
	}
	first := &expr{op: "fold", bits: args[1].bits, group: len(t.folds), scope: scope, args: args}
	field := func(i int) *expr {
		if i == 0 {
			return first
		}
		return &expr{op: "fold", bits: args[i+1].bits, group: first.group, index: i, scope: scope, args: args}
	}
	for i, name := range names {
		vars[name] = field(i)
	}
	if c := scope.control; c != nil && c.returnIndex >= 0 {
		vars[returned] = field(c.returnIndex)
		vars[resultValue] = field(c.returnIndex + 1)
		if scope.parent != nil {
			vars[running] = negate(vars[returned])
		}
	}
	t.folds = append(t.folds, first)
	for i := firstCheck; i < len(t.safety); i++ {
		t.safety[i] = node("allSteps", 0, first, t.safety[i])
	}
	return nil
}

// A branch has its own locals. Merge only the bindings that were visible
// before the condition. Both arms are lowered with their own safety guards.
func (t *target) loopBranch(s *ast.IfStmt, env map[string]*expr) error {
	if s.Init != nil {
		return fmt.Errorf("loop guards cannot declare variables")
	}
	var other []ast.Stmt
	switch x := s.Else.(type) {
	case *ast.BlockStmt:
		other = x.List
	case *ast.IfStmt:
		other = []ast.Stmt{x}
	case nil:
	default:
		return fmt.Errorf("expected an else block")
	}
	cond, err := t.lowerExpr(s.Cond, env, t.info)
	if err != nil {
		return err
	}
	branch := func(body []ast.Stmt, guard *expr) (map[string]*expr, error) {
		local := maps.Clone(env)
		_, err := t.under(guard, func() (*expr, error) { return nil, t.iteration(body, local) })
		return local, err
	}
	yes, err := branch(s.Body.List, cond)
	if err != nil {
		return err
	}
	no, err := branch(other, node("!", 0, cond))
	if err != nil {
		return err
	}
	return mergeBindings(env, cond, yes, no)
}

// Model one iteration in statement order. Locals are initialized anew on
// every iteration and may become accumulators of a nested loop.
func (t *target) iteration(body []ast.Stmt, env map[string]*expr) error {
	for pos, stmt := range body {
		if !literal(env[running], "true") {
			return t.remainder(body[pos:], env)
		}
		var name, op string
		var rhs ast.Expr
		switch a := stmt.(type) {
		case *ast.BranchStmt, *ast.ReturnStmt:
			if err := t.jump(stmt, env); err != nil {
				return err
			}
			continue
		case *ast.ForStmt, *ast.RangeStmt:
			if err := t.loop(stmt, env); err != nil {
				return err
			}
			continue
		case *ast.IfStmt:
			if err := t.loopBranch(a, env); err != nil {
				return err
			}
			continue
		case *ast.DeclStmt:
			if err := t.bind(stmt, env); err != nil {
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
			if a.Tok == token.DEFINE {
				if err := t.bind(stmt, env); err != nil {
					return err
				}
				continue
			}
			if len(a.Lhs) != 1 || len(a.Rhs) != 1 {
				return fmt.Errorf("expected a single accumulator update")
			}
			name, rhs = ident(a.Lhs[0]), a.Rhs[0]
			switch a.Tok {
			case token.ASSIGN:
				op = "="
			case token.ADD_ASSIGN:
				op = "+"
			case token.MUL_ASSIGN:
				op = "*"
			case token.SUB_ASSIGN:
				op = "-"
			default:
				return fmt.Errorf("unsupported loop assignment %s", a.Tok)
			}
		default:
			return fmt.Errorf("unsupported loop statement %T", stmt)
		}
		old := env[name]
		if old == nil || t.scope.protected(name) {
			return fmt.Errorf("expected writable scalar accumulator, got %q", name)
		}
		v := num(1, old.bits)
		if rhs != nil {
			var err error
			v, err = t.lowerExpr(rhs, env, t.info)
			if err != nil {
				return err
			}
		}
		if op != "=" {
			v = node(op, old.bits, old, v)
		}
		if !withinLimit(v) {
			return fmt.Errorf("loop expansion exceeds 256 nodes")
		}
		env[name] = v
	}
	return nil
}
