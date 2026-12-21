package ldd

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// A fresh channel is used exactly twice: a single worker sends a pure scalar,
// then the parent receives it unconditionally. There are no worker-to-worker
// dependencies, mutable inputs or observable scheduling decisions. Assuming
// runnable workers make progress, each receive denotes its worker's expression.
type handoff struct {
	value  ast.Expr
	joined bool
}

type forks struct {
	info     *types.Info
	channels map[types.Object]*handoff
}

func (t *target) lowerForks() error {
	hasWorker := false
	ast.Inspect(t.fn.Body, func(n ast.Node) bool {
		if _, ok := n.(*ast.GoStmt); ok {
			hasWorker = true
		}
		return !hasWorker
	})
	if !hasWorker {
		return nil
	}
	t.forked = true
	if !t.scalarOnly() {
		return fmt.Errorf("fork/join requires scalar parameters")
	}

	f := forks{t.info, make(map[types.Object]*handoff)}
	var out []ast.Stmt
	for _, stmt := range t.fn.Body.List {
		switch s := stmt.(type) {
		case *ast.AssignStmt:
			if s.Tok != token.DEFINE || len(s.Lhs) != 1 || len(s.Rhs) != 1 {
				return fmt.Errorf("fork/join requires immutable single-variable declarations")
			}
			id, ok := s.Lhs[0].(*ast.Ident)
			if !ok || id.Name == "_" || reserved(id.Name) {
				return fmt.Errorf("expected a fresh local name in fork/join")
			}
			def := t.info.Defs[id]
			if ch, ok := def.Type().(*types.Chan); ok {
				if err := f.channel(def, ch, s.Rhs[0]); err != nil {
					return err
				}
				continue
			}
			if _, ok := widths[def.Type().String()]; !ok {
				return fmt.Errorf("fork/join requires scalar locals")
			}
			if err := f.rewrite(&s.Rhs[0], true, nil); err != nil {
				return err
			}
		case *ast.GoStmt:
			if err := f.worker(s.Call); err != nil {
				return err
			}
			continue
		case *ast.ReturnStmt:
			if len(s.Results) != 1 {
				return fmt.Errorf("expected a single scalar result")
			}
			if err := f.rewrite(&s.Results[0], true, nil); err != nil {
				return err
			}
		default:
			return fmt.Errorf("fork/join requires straight-line code, got %T", stmt)
		}
		out = append(out, stmt)
	}
	for def, h := range f.channels {
		if !h.joined {
			return fmt.Errorf("channel %s requires one send and one unconditional receive", def.Name())
		}
	}
	t.fn.Body.List = out
	return nil
}

func (f *forks) channel(def types.Object, ch *types.Chan, rhs ast.Expr) error {
	call, ok := ast.Unparen(rhs).(*ast.CallExpr)
	_, scalar := widths[ch.Elem().String()]
	if !ok || !scalar || ch.Dir() != types.SendRecv || len(call.Args) < 1 || len(call.Args) > 2 {
		return fmt.Errorf("expected a fresh bidirectional channel of unsigned words or bool")
	}
	fn, ok := ast.Unparen(call.Fun).(*ast.Ident)
	if !ok || f.info.Uses[fn] != types.Universe.Lookup("make") {
		return fmt.Errorf("channel %s must be created with make", def.Name())
	}
	if len(call.Args) == 2 {
		n, ok := ast.Unparen(call.Args[1]).(*ast.BasicLit)
		if !ok || (n.Value != "0" && n.Value != "1") {
			return fmt.Errorf("channel capacity must be 0 or 1")
		}
	}
	f.channels[def] = &handoff{}
	return nil
}

func (f *forks) lookup(e ast.Expr) *handoff {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		return f.channels[f.info.Uses[id]]
	}
	return nil
}

func (f *forks) worker(call *ast.CallExpr) error {
	fn, ok := ast.Unparen(call.Fun).(*ast.FuncLit)
	if !ok || fn.Type.Results != nil || len(fn.Body.List) != 1 || call.Ellipsis.IsValid() {
		return fmt.Errorf("worker must be an anonymous function containing one send")
	}
	send, ok := fn.Body.List[0].(*ast.SendStmt)
	if !ok {
		return fmt.Errorf("worker must contain exactly one send")
	}
	h := f.lookup(send.Chan)
	if h == nil || h.value != nil {
		return fmt.Errorf("worker must send once on its own fresh channel")
	}
	// Explicit arguments may only copy immutable scalar variables. Substitute
	// by go/types object identity, never by spelling or source position.
	bind := map[types.Object]ast.Expr{}
	for _, field := range fn.Type.Params.List {
		for _, name := range field.Names {
			param := f.info.Defs[name]
			if name.Name == "_" || reserved(name.Name) || len(bind) >= len(call.Args) {
				return fmt.Errorf("expected named worker parameters")
			}
			if _, prev := param.Parent().Parent().LookupParent(name.Name, name.Pos()); prev != nil {
				return fmt.Errorf("worker parameter shadows %s", name)
			}
			arg, ok := ast.Unparen(call.Args[len(bind)]).(*ast.Ident)
			_, scalar := widths[param.Type().String()]
			_, variable := f.info.Uses[arg].(*types.Var)
			if !ok || !scalar || !variable {
				return fmt.Errorf("worker arguments must be scalar variables")
			}
			bind[param] = arg
		}
	}
	if len(bind) != len(call.Args) {
		return fmt.Errorf("expected one argument per named worker parameter")
	}
	if err := f.rewrite(&send.Value, false, bind); err != nil {
		return err
	}
	h.value = send.Value
	return nil
}

// Preserve original expression nodes for go/types, including constant types
// and intermediate word sizes. The ordinary scalar lowerer checks operators,
// conversions and types after substitution.
func (f *forks) rewrite(slot *ast.Expr, mayJoin bool, bind map[types.Object]ast.Expr) error {
	switch v := (*slot).(type) {
	case *ast.Ident:
		obj := f.info.Uses[v]
		if f.channels[obj] != nil {
			return fmt.Errorf("channel %s may only appear in a send or receive", v)
		}
		if arg := bind[obj]; arg != nil {
			*slot = arg
		}
	case *ast.BasicLit:
	case *ast.ParenExpr:
		return f.rewrite(&v.X, mayJoin, bind)
	case *ast.UnaryExpr:
		if v.Op == token.NOT {
			return f.rewrite(&v.X, mayJoin, bind)
		}
		h := f.lookup(v.X)
		if !mayJoin || v.Op != token.ARROW || h == nil || h.value == nil || h.joined {
			return fmt.Errorf("expected one unconditional parent receive after each worker launch")
		}
		*slot = h.value
		h.joined = true
	case *ast.BinaryExpr:
		// Moving a potentially panicking worker expression to a receive is
		// unsound even when the parent eventually discards the result.
		switch v.Op {
		case token.ADD, token.SUB, token.MUL, token.LAND, token.LOR,
			token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		default:
			return fmt.Errorf("unsupported fork/join operator %s", v.Op)
		}
		if err := f.rewrite(&v.X, mayJoin, bind); err != nil {
			return err
		}
		return f.rewrite(&v.Y, mayJoin && v.Op != token.LAND && v.Op != token.LOR, bind)
	case *ast.CallExpr:
		fn, ok := v.Fun.(*ast.Ident)
		if !ok || (fn.Name != "min" && fn.Name != "max" && widths[fn.Name] == 0) || f.info.Uses[fn] != types.Universe.Lookup(fn.Name) {
			return fmt.Errorf("fork/join only supports scalar built-ins")
		}
		for i := range v.Args {
			if err := f.rewrite(&v.Args[i], mayJoin, bind); err != nil {
				return err
			}
		}
	default:
		return fmt.Errorf("unsupported fork/join expression %T", *slot)
	}
	return nil
}
