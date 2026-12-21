package ldd

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
)

// A scalar recurrence has exactly one self-reference, in the step:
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
		return nil, fmt.Errorf("recursion requires scalar inputs, a zero guard and a single recursive step")
	}
	name := params.At(0).Name()
	input := vars[name]
	if input == nil || input.bits <= 0 {
		return nil, fmt.Errorf("recursion requires an unsigned first parameter %s", name)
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

	// Compute F(0) once. A fold step at i represents F(i+1) with F(i)
	// supplied by prev. Since i < n, the successor fits the input word.
	// A contract maximum only narrows the domain, never the number of terms.
	local := maps.Clone(vars)
	local[name] = zero(input.bits)
	stop, err := t.lowerExpr(base, local, t.info)
	if err != nil {
		return nil, err
	}
	local[name] = node("+", input.bits, node("iter", input.bits), num(1, input.bits))
	t.recursive = node("prev", t.result)
	defer func() { t.recursive = nil }()
	next, err := t.lowerExpr(step, local, t.info)
	if err != nil {
		return nil, err
	}
	if !withinLimit(stop) || !withinLimit(next) {
		return nil, fmt.Errorf("recursive expression exceeds 256 expanded nodes")
	}
	fold := node("fold", t.result, input, stop, next)
	t.folds = append(t.folds, fold)
	return fold, nil
}
