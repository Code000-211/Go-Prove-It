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
		case *ast.AssignStmt:
			if v.Tok != token.DEFINE || len(v.Lhs) != 1 || len(v.Rhs) != 1 {
				return nil, fmt.Errorf("only single immutable locals (:=) are supported")
			}
			id, ok := v.Lhs[0].(*ast.Ident)
			if !ok || id.Name == "_" || reserved(id.Name) || vars[id.Name] != nil {
				return nil, fmt.Errorf("unsupported binding or shadowed variable")
			}
			if _, ok := widths[t.info.Defs[id].Type().String()]; !ok {
				return nil, fmt.Errorf("unsupported local type for %s", id)
			}
			val, err := lowerExpr(v.Rhs[0], vars, t.info)
			if err != nil {
				return nil, err
			}
			vars[id.Name] = val
		case *ast.ReturnStmt:
			if !last || len(v.Results) != 1 {
				return nil, fmt.Errorf("expected a single terminal return")
			}
			return lowerExpr(v.Results[0], vars, t.info)
		case *ast.IfStmt:
			if v.Init != nil || v.Else != nil && !last {
				return nil, fmt.Errorf("unsupported if statement, use a returning guard")
			}
			cond, err := lowerExpr(v.Cond, vars, t.info)
			if err != nil {
				return nil, err
			}
			yes, err := t.block(v.Body.List, maps.Clone(vars))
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
			no, err := t.block(rest, vars)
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
func lowerExpr(e ast.Expr, vars map[string]*expr, info *types.Info) (*expr, error) {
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
	case *ast.ParenExpr:
		return lowerExpr(v.X, vars, info)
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
		if !ok || v.Ellipsis.IsValid() || !((fn.Name == "min" || fn.Name == "max") && len(v.Args) == 2 || info == nil && fn.Name == "choose" && len(v.Args) == 3) {
			return nil, fmt.Errorf("unsupported call %s", types.ExprString(v.Fun))
		}
		op = fn.Name
		operands = v.Args
	default:
		return nil, fmt.Errorf("unsupported expression %T", e)
	}
	var args []*expr
	for _, arg := range operands {
		a, err := lowerExpr(arg, vars, info)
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
	case "+", "-", "*", "min", "max":
		if op == "*" && a.op != "lit" && b.op != "lit" {
			return nil, fmt.Errorf("multiplication requires a constant operand")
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
		case "+", "-", "*", "<", ">", "<=", ">=", "==", "!=", "&&", "||":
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
