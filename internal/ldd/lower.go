package ldd

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"strings"
)

func node(op string, bits int, args ...*expr) *expr { return &expr{op: op, bits: bits, args: args} }

// A block must end in a return on every path. An early-return guard becomes
// a conditional whose false arm is the remainder of the block.
func (t *target) block(stmts []ast.Stmt, vars map[string]*expr) (*expr, error) {
	for i, s := range stmts {
		last := i == len(stmts)-1
		switch v := s.(type) {
		case *ast.AssignStmt, *ast.DeclStmt:
			if err := t.bind(s, vars); err != nil {
				return nil, err
			}
		case *ast.ForStmt, *ast.RangeStmt:
			if err := t.loop(s, vars); err != nil {
				return nil, err
			}
			if hit := vars[returned]; hit != nil {
				value := vars[resultValue]
				delete(vars, returned)
				delete(vars, resultValue)
				rest, err := t.under(negate(hit), func() (*expr, error) { return t.block(stmts[i+1:], vars) })
				if err != nil {
					return nil, err
				}
				return selectValue(hit, value, rest), nil
			}
		case *ast.ReturnStmt:
			if !last || len(v.Results) != 1 {
				return nil, fmt.Errorf("expected a single terminal return")
			}
			return t.lowerExpr(v.Results[0], vars, t.info)
		case *ast.IfStmt:
			if v.Init != nil || v.Else != nil && !last {
				return nil, fmt.Errorf("unsupported if statement, use a returning guard")
			}
			cond, err := t.lowerExpr(v.Cond, vars, t.info)
			if err != nil {
				return nil, err
			}
			yes, err := t.under(cond, func() (*expr, error) { return t.block(v.Body.List, maps.Clone(vars)) })
			if err != nil {
				return nil, err
			}
			rest := stmts[i+1:]
			switch other := v.Else.(type) {
			case *ast.BlockStmt:
				rest = other.List
			case *ast.IfStmt:
				rest = []ast.Stmt{other}
			}
			no, err := t.under(node("!", 0, cond), func() (*expr, error) { return t.block(rest, vars) })
			if err != nil {
				return nil, err
			}
			return node("if", t.result, cond, yes, no), nil
		default:
			return nil, fmt.Errorf("unsupported statement %T at line %d", s, t.fs.PositionFor(s.Pos(), false).Line)
		}
	}
	return nil, fmt.Errorf("each branch must return a value")
}

// A nil type table selects specification arithmetic. A specification has no
// access to function locals, package names, Go calls or raw Lean syntax.
func (t *target) lowerExpr(e ast.Expr, vars map[string]*expr, info *types.Info) (*expr, error) {
	if info != nil {
		// Go evaluates constant subexpressions exactly before converting them.
		if tv := info.Types[e]; tv.Value != nil {
			if !supportedConstant(e) {
				return nil, fmt.Errorf("unsupported constant expression %s", types.ExprString(e))
			}
			switch tv.Value.Kind() {
			case constant.Bool:
				return &expr{op: "lit", value: tv.Value.String()}, nil
			case constant.Int:
				bits, ok := widths[tv.Type.String()]
				if tv.Type.String() == "int" && constant.Sign(tv.Value) >= 0 {
					bits, ok = indexBits, true
				}
				if ok && bits > 0 {
					return &expr{op: "lit", bits: bits, value: tv.Value.ExactString()}, nil
				}
			}
			return nil, fmt.Errorf("unsupported constant type %s", tv.Type)
		}
	}
	var op string
	var operands []ast.Expr
	switch v := e.(type) {
	case *ast.Ident:
		if x := vars[v.Name]; x != nil {
			return x, nil
		}
		if v.Name == "true" || v.Name == "false" {
			return &expr{op: "lit", value: v.Name}, nil
		}
		return nil, fmt.Errorf("unknown variable %s", v)
	case *ast.BasicLit:
		if info != nil || v.Kind != token.INT || len(v.Value) > 78 || len(v.Value) > 1 && v.Value[0] == '0' || strings.Trim(v.Value, "0123456789") != "" {
			return nil, fmt.Errorf("expected a decimal natural number (up to 78 digits)")
		}
		return &expr{op: "lit", bits: -1, value: v.Value}, nil
	case *ast.IndexExpr:
		return t.index(v, vars, info)
	case *ast.SelectorExpr:
		return fieldExpr(v, vars)
	case *ast.ParenExpr:
		return t.lowerExpr(v.X, vars, info)
	case *ast.BinaryExpr:
		op = v.Op.String()
		operands = []ast.Expr{v.X, v.Y}
	case *ast.UnaryExpr:
		if v.Op != token.NOT {
			return nil, fmt.Errorf("unsupported unary operator %s", v.Op)
		}
		op = "!"
		operands = []ast.Expr{v.X}
	case *ast.CallExpr:
		fn, ok := v.Fun.(*ast.Ident)
		if !ok || v.Ellipsis.IsValid() {
			return nil, fmt.Errorf("unsupported call %s", types.ExprString(v))
		}
		if info != nil && t.recursive != nil && fn.Name == t.fn.Name.Name {
			return t.recursive, nil
		}
		if fn.Name == "len" && len(v.Args) == 1 {
			if seq := t.sequences[ident(v.Args[0])]; seq != nil {
				x := *seq.length
				if info == nil {
					x.bits = -1
				}
				return &x, nil
			}
		}
		if info != nil && fn.Name == "int" && len(v.Args) == 1 {
			x, err := t.lowerExpr(v.Args[0], vars, info)
			if err != nil {
				return nil, err
			}
			if (x.op == "var" || x.op == "lit" || x.op == "iter" || x.op == "prev" || x.op == "read" || x.op == "slot") && x.bits > 0 && x.bits <= indexBits {
				copy := *x
				copy.bits = indexBits
				return &copy, nil
			}
		}
		if info == nil {
			switch fn.Name {
			case "prev", "index", "term":
				return t.seriesCall(fn.Name, v.Args, vars)
			case "old":
				if t.hint != nil && len(v.Args) == 1 {
					for i, name := range t.names {
						if name == ident(v.Args[0]) {
							bits := -1
							if t.widths[i] == 0 {
								bits = 0
							}
							return &expr{op: "var", index: i, bits: bits}, nil
						}
					}
				}
			case "counter":
				if t.hint != nil && len(v.Args) == 0 && t.hint.index != nil {
					x := *t.hint.index
					x.bits = -1
					return &x, nil
				}
			case "has":
				if len(v.Args) == 2 {
					_, present, err := t.mapRead(&ast.IndexExpr{X: v.Args[0], Index: v.Args[1]}, vars, nil)
					return present, err
				}
			case "sumPowers":
				if len(v.Args) == 2 {
					count, err := t.lowerExpr(v.Args[0], vars, nil)
					if err != nil {
						return nil, err
					}
					d, err := indexLiteral(v.Args[1])
					if err != nil || count.bits == 0 || literal(d, "0") {
						return nil, fmt.Errorf("sumPowers requires a natural and a positive decimal degree")
					}
					// The three closed forms duplicate their argument in Lean.
					// Enforce the same nesting check as the named aliases.
					if alias := map[string]string{"1": "triangle", "2": "sumSquares", "3": "sumCubes"}[d.value]; alias != "" {
						if containsOp(count, alias) {
							return nil, fmt.Errorf("nested %s is unsupported", alias)
						}
						return node(alias, -1, count), nil
					}
					return node("sumPowers", -1, count, d), nil
				}
			case "pow", "gcd":
				if len(v.Args) == 2 {
					a, err := t.lowerExpr(v.Args[0], vars, nil)
					if err != nil {
						return nil, err
					}
					b, err := t.lowerExpr(v.Args[1], vars, nil)
					if err != nil {
						return nil, err
					}
					if a.bits != 0 && b.bits != 0 {
						return node(fn.Name, -1, a, b), nil
					}
				}
			case "triangle", "sumSquares", "sumCubes", "factorial":
				if len(v.Args) == 1 {
					x, err := t.lowerExpr(v.Args[0], vars, nil)
					if err != nil {
						return nil, err
					}
					if x.bits != 0 && !containsOp(x, fn.Name) {
						return node(fn.Name, -1, x), nil
					}
				}
			case "indexOf", "contains":
				if len(v.Args) == 2 {
					seq := t.sequences[ident(v.Args[0])]
					key, err := t.lowerExpr(v.Args[1], vars, nil)
					if err != nil {
						return nil, err
					}
					if seq != nil && t.indexed && (seq.elem == 0) == (key.bits == 0) {
						index := findIndex(seq.length.index, seq.length, key)
						if fn.Name == "contains" {
							return node("<", 0, index, seq.length), nil
						}
						return index, nil
					}
				}
			case "sum":
				if len(v.Args) == 1 {
					return t.sliceSum(ident(v.Args[0]))
				}
			case "wrap8", "wrap16", "wrap32", "wrap64":
				if len(v.Args) == 1 {
					x, err := t.lowerExpr(v.Args[0], vars, nil)
					if err != nil {
						return nil, err
					}
					if x.bits != 0 {
						wrapped := node("wrap", -1, x)
						wrapped.index = widths["uint"+fn.Name[4:]]
						return wrapped, nil
					}
				}
			}
		}
		if !((fn.Name == "min" || fn.Name == "max") && len(v.Args) == 2 || info == nil && fn.Name == "choose" && len(v.Args) == 3) {
			return nil, fmt.Errorf("unsupported call %s", types.ExprString(v.Fun))
		}
		op = fn.Name
		operands = v.Args
	default:
		return nil, fmt.Errorf("unsupported expression %T", e)
	}
	var args []*expr
	for i, arg := range operands {
		lower := func() (*expr, error) { return t.lowerExpr(arg, vars, info) }
		var a *expr
		var err error
		if i > 0 && (op == "&&" || op == "||" || op == "choose") {
			guard := args[0]
			if op == "||" || i == 2 {
				guard = node("!", 0, guard)
			}
			a, err = t.under(guard, lower)
		} else {
			a, err = lower()
		}
		if err != nil {
			return nil, err
		}
		args = append(args, a)
	}
	a, b := args[0], args[len(args)-1]
	switch op {
	case "choose":
		if a.bits == 0 && args[1].bits == b.bits {
			return node("if", b.bits, args...), nil
		}
	case "&&", "||", "!":
		if a.bits == 0 && b.bits == 0 {
			return node(op, 0, args...), nil
		}
	case "==", "!=":
		if a.bits == b.bits {
			return node(op, 0, args...), nil
		}
	case "<", "<=", ">", ">=":
		if a.bits != 0 && a.bits == b.bits {
			return node(op, 0, args...), nil
		}
	case "/", "%":
		if a.bits != 0 && a.bits != indexBits && b.bits == a.bits && b.op == "lit" && !literal(b, "0") {
			return node(op, a.bits, a, b), nil
		}
		if t.flow != nil && info != nil && a.bits > 0 && a.bits != indexBits && b.bits == a.bits {
			t.require(node("!=", 0, b, zero(b.bits)), false)
			return node(op, a.bits, a, b), nil
		}
		return nil, fmt.Errorf("division and remainder require a positive constant divisor")
	case "+", "-", "*", "min", "max":
		if a.bits == indexBits {
			return nil, fmt.Errorf("signed int arithmetic is unsupported")
		}
		if a.bits != 0 && a.bits == b.bits {
			return node(op, a.bits, args...), nil
		}
	default:
		return nil, fmt.Errorf("unsupported operator %q", op)
	}
	return nil, fmt.Errorf("incompatible operands for %s", op)
}

// Reject operations outside the fragment even if go/types could fold them.
// In particular, an isolated function could mistake a package helper for len.
func supportedConstant(e ast.Expr) bool {
	switch v := e.(type) {
	case *ast.BasicLit:
		return v.Kind == token.INT
	case *ast.Ident:
		return v.Name == "true" || v.Name == "false"
	case *ast.ParenExpr:
		return supportedConstant(v.X)
	case *ast.UnaryExpr:
		return v.Op == token.NOT && supportedConstant(v.X)
	case *ast.BinaryExpr:
		switch v.Op.String() {
		case "+", "-", "*", "/", "%", "<", ">", "<=", ">=", "==", "!=", "&&", "||":
			return supportedConstant(v.X) && supportedConstant(v.Y)
		}
	case *ast.CallExpr:
		fn, ok := v.Fun.(*ast.Ident)
		if !ok {
			return false
		}
		if (fn.Name == "min" || fn.Name == "max") && len(v.Args) == 2 {
			return supportedConstant(v.Args[0]) && supportedConstant(v.Args[1])
		}
		return widths[fn.Name] > 0 && len(v.Args) == 1 && supportedConstant(v.Args[0])
	}
	return false
}

func (t *target) fresh(id *ast.Ident, vars map[string]*expr) bool {
	return id != nil && id.Name != "_" && !reserved(id.Name) && !t.aggregates[id.Name] && vars[id.Name] == nil && t.info.Defs[id] != nil
}

func (t *target) bind(stmt ast.Stmt, vars map[string]*expr) error {
	var names []*ast.Ident
	var rhs ast.Expr
	switch v := stmt.(type) {
	case *ast.AssignStmt:
		if v.Tok != token.DEFINE || len(v.Lhs) > 2 || len(v.Rhs) != 1 {
			return fmt.Errorf("expected a fresh local or comma-ok map lookup")
		}
		for _, e := range v.Lhs {
			id, ok := e.(*ast.Ident)
			if !ok {
				return fmt.Errorf("expected an identifier")
			}
			names = append(names, id)
		}
		rhs = v.Rhs[0]
	case *ast.DeclStmt:
		decl, ok := v.Decl.(*ast.GenDecl)
		if !ok || decl.Tok != token.VAR || len(decl.Specs) != 1 {
			return fmt.Errorf("expected a single var declaration")
		}
		spec := decl.Specs[0].(*ast.ValueSpec)
		if len(spec.Names) != 1 || len(spec.Values) > 1 {
			return fmt.Errorf("expected a single local")
		}
		names = spec.Names
		if len(spec.Values) == 1 {
			rhs = spec.Values[0]
		}
	}
	for _, id := range names {
		if len(names) == 2 && id.Name == "_" {
			continue
		}
		if !t.fresh(id, vars) {
			return fmt.Errorf("unsupported binding or shadowed variable %s", id)
		}
		if _, ok := widths[t.info.Defs[id].Type().String()]; !ok {
			return fmt.Errorf("unsupported local type for %s", id)
		}
	}
	if len(names) == 2 {
		idx, ok := ast.Unparen(rhs).(*ast.IndexExpr)
		if !ok {
			return fmt.Errorf("expected comma-ok map lookup")
		}
		value, present, err := t.mapRead(idx, vars, t.info)
		if err != nil {
			return err
		}
		for i, v := range []*expr{value, present} {
			if names[i].Name != "_" {
				vars[names[i].Name] = v
			}
		}
		return nil
	}
	id := names[0]
	val := zero(widths[t.info.Defs[id].Type().String()])
	if rhs != nil {
		x, err := t.lowerExpr(rhs, vars, t.info)
		if err != nil {
			return err
		}
		val = x
	}
	vars[id.Name] = val
	return nil
}
