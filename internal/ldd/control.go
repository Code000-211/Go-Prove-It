package ldd

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
)

// These bindings are private to a single symbolic iteration. They cannot
// collide with Go identifiers. Only break and return survive a back edge.
const (
	running     = "#running"
	broken      = "#break"
	returned    = "#return"
	resultValue = "#result"
)

func boolean(b bool) *expr {
	if b {
		return &expr{op: "lit", value: "true"}
	}
	return zero(0)
}

func negate(c *expr) *expr {
	switch {
	case literal(c, "true"):
		return boolean(false)
	case literal(c, "false"):
		return boolean(true)
	case c.op == "!":
		return c.args[0]
	}
	return node("!", 0, c)
}

func selectValue(c, yes, no *expr) *expr {
	switch {
	case yes == no || literal(c, "true"):
		return yes
	case literal(c, "false"):
		return no
	case literal(yes, "true") && literal(no, "false"):
		return c
	case literal(yes, "false") && literal(no, "true"):
		return negate(c)
	case yes.op == "lit" && no.op == "lit" && yes.value == no.value:
		return yes
	}
	return node("if", yes.bits, c, yes, no)
}

// A return escapes every enclosing loop. A break belongs to the nearest
// loop. A continue never needs a persistent flag.
type loopControl struct {
	breakIndex, returnIndex int
	stopped                 *expr
}

func controlFields(body []ast.Stmt, first int) *loopControl {
	var breaks, returns bool
	for _, stmt := range body {
		ast.Inspect(stmt, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.ForStmt, *ast.RangeStmt, *ast.FuncLit:
				return false
			case *ast.BranchStmt:
				breaks = breaks || x.Tok == token.BREAK
			}
			return true
		})
		ast.Inspect(stmt, func(n ast.Node) bool {
			switch n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.ReturnStmt:
				returns = true
			}
			return !returns
		})
	}
	if !breaks && !returns {
		return nil
	}
	ctrl := &loopControl{breakIndex: -1, returnIndex: -1}
	if breaks {
		ctrl.breakIndex = first
		first++
	}
	if returns {
		ctrl.returnIndex = first
	}
	return ctrl
}

func (s *loopScope) prior(index, bits int) *expr {
	return &expr{op: "prev", bits: bits, index: index, scope: s}
}

func (s *loopScope) startControl(args []*expr, result int) []*expr {
	c := s.control
	if c == nil {
		return args
	}
	if c.breakIndex >= 0 {
		args = append(args, boolean(false))
		c.stopped = s.prior(c.breakIndex, 0)
	}
	if c.returnIndex >= 0 {
		args = append(args, boolean(false), zero(result))
		ret := s.prior(c.returnIndex, 0)
		if c.stopped != nil {
			c.stopped = node("||", 0, c.stopped, ret)
		} else {
			c.stopped = ret
		}
	}
	return args
}

// Freeze the entire state after the first exit, including the saved return
// value. The same guard controls safety checks inside the translated body.
func (s *loopScope) finishControl(args []*expr, env map[string]*expr) []*expr {
	c := s.control
	if c == nil {
		return args
	}
	if c.breakIndex >= 0 {
		args = append(args, env[broken])
	}
	if c.returnIndex >= 0 {
		args = append(args, env[returned], env[resultValue])
	}
	for j := 0; j < s.arity; j++ {
		i := 1 + s.arity + j
		args[i] = node("if", args[i].bits, c.stopped, s.prior(j, args[i].bits), args[i])
	}
	return args
}

func (t *target) jump(stmt ast.Stmt, env map[string]*expr) error {
	switch x := stmt.(type) {
	case *ast.BranchStmt:
		if x.Label != nil || (x.Tok != token.BREAK && x.Tok != token.CONTINUE) {
			return fmt.Errorf("only unlabeled break and continue are supported")
		}
		if x.Tok == token.BREAK {
			env[broken] = boolean(true)
		}
	case *ast.ReturnStmt:
		if len(x.Results) != 1 {
			return fmt.Errorf("expected a single return value")
		}
		v, err := t.lowerExpr(x.Results[0], env, t.info)
		if err != nil {
			return err
		}
		env[returned], env[resultValue] = boolean(true), v
	}
	env[running] = boolean(false)
	return nil
}

// Execute the remaining statements only on paths that reached them. Keep
// completed paths intact, and still validate statically unreachable code.
func (t *target) remainder(body []ast.Stmt, env map[string]*expr) error {
	guard := env[running]
	next := maps.Clone(env)
	next[running] = boolean(true)
	_, err := t.under(guard, func() (*expr, error) { return nil, t.iteration(body, next) })
	if err != nil {
		return err
	}
	return mergeBindings(env, guard, next, env)
}

func mergeBindings(env map[string]*expr, cond *expr, yes, no map[string]*expr) error {
	for name := range env {
		v := selectValue(cond, yes[name], no[name])
		if !withinLimit(v) {
			return fmt.Errorf("conditional update exceeds 256 nodes")
		}
		env[name] = v
	}
	return nil
}
