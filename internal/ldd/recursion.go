package ldd

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
)

// A bounded recursive function has exactly one self-reference, in the step:
// if n == 0 { return base }; return ... F(n-1, unchanged...) ...
func (t *target) lowerBody(vars map[string]*expr) (*expr, error) {
	fn := t.info.Defs[t.fn.Name]
	refs := 0
	ast.Inspect(t.fn.Body, func(node ast.Node) bool {
		if id, ok := node.(*ast.Ident); ok && t.info.Uses[id] == fn {
			refs++
		}
		return true
	})
	body := t.fn.Body.List
	if refs == 0 {
		return t.block(body, vars)
	}
	params := fn.Type().(*types.Signature).Params()
	if refs != 1 || !t.scalarOnly() || t.forked || params.Len() == 0 || len(body) != 2 {
		return nil, fmt.Errorf("bounded recursion requires scalar inputs, a zero guard and a single recursive step")
	}
	name := params.At(0).Name()
	input := vars[name]
	limit, ok := t.contract.Max[name]
	if input == nil || input.bits <= 0 || !ok || limit > maxSteps {
		return nil, fmt.Errorf("bounded recursion needs an unsigned first parameter %s with an explicit maximum of at most %d", name, maxSteps)
	}
	isParam := func(e ast.Expr, i int) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && t.info.Uses[id] == params.At(i)
	}
	guard, ok := body[0].(*ast.IfStmt)
	if !ok || guard.Init != nil || guard.Else != nil || len(guard.Body.List) != 1 {
		return nil, fmt.Errorf("expected a single returning guard before recursion")
	}
	cond, ok := ast.Unparen(guard.Cond).(*ast.BinaryExpr)
	base, step := foldReturn(guard.Body.List[0]), foldReturn(body[1])
	if !ok || cond.Op != token.EQL || !isParam(cond.X, 0) || !foldInt(cond.Y, "0") || base == nil || step == nil {
		return nil, fmt.Errorf("expected if %s == 0 { return base } followed by a recursive return", name)
	}
	var call *ast.CallExpr
	ast.Inspect(step, func(node ast.Node) bool {
		if c, ok := node.(*ast.CallExpr); ok {
			if id, ok := c.Fun.(*ast.Ident); ok && t.info.Uses[id] == fn {
				call = c
			}
		}
		return true
	})
	if call == nil || call.Ellipsis.IsValid() || len(call.Args) != params.Len() {
		return nil, fmt.Errorf("expected a direct self-call in the recursive return")
	}
	dec, ok := ast.Unparen(call.Args[0]).(*ast.BinaryExpr)
	if !ok || dec.Op != token.SUB || !isParam(dec.X, 0) || !foldInt(dec.Y, "1") {
		return nil, fmt.Errorf("recursive call must decrease %s by one", name)
	}
	for i := 1; i < params.Len(); i++ {
		if !isParam(call.Args[i], i) {
			return nil, fmt.Errorf("recursive call must preserve parameter %s", params.At(i).Name())
		}
	}

	// At depth d the argument is n-d. The bound forces a base return at
	// depth limit. Each step uses the previous term once, keeping size linear.
	local := maps.Clone(vars)
	local[name] = zero(input.bits)
	stop, err := t.lowerExpr(base, local, t.info)
	if err != nil {
		return nil, err
	}
	defer func() { t.recursive = nil }()
	out := stop
	// Even a zero bound must validate the syntax of the unreachable step.
	for k := max(limit, 1); k > 0; k-- {
		depth := num(k-1, input.bits)
		active := node(">", 0, input, depth)
		local[name] = input
		if k > 1 {
			local[name] = node("-", input.bits, input, depth)
		}
		t.recursive = out
		next, err := t.under(active, func() (*expr, error) { return t.lowerExpr(step, local, t.info) })
		if err != nil {
			return nil, err
		}
		if !withinLimit(next) {
			return nil, fmt.Errorf("recursive expression exceeds 256 expanded nodes")
		}
		if limit != 0 {
			out = node("if", t.result, active, next, stop)
		}
	}
	return out, nil
}
