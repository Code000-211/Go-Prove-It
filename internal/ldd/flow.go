package ldd

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// Each cut is a loop test or a target of a backward goto. A transition runs
// from one cut to the next, to a return, or to a failed safety check. In
// particular, jumping to a labeled for executes its initializer again,
// whereas continuing that loop goes to its post statement.
type flow struct {
	witness      traceLength
	slots        []*expr
	names        []string
	vars         map[string]*expr
	initial      []*expr
	heads        []*flowHead
	start        *transition
	labels       map[string]*instruction
	back         map[string]bool
	written      map[string]bool
	budget       int
	explicitRank bool
}

type flowHead struct {
	id                 int
	pos                token.Pos
	label              string
	parent             *flowHead
	node               *instruction
	body               *transition
	condition, measure *expr
	custom, fixedRank  bool
	bounds             int
	invariant          []*expr
	index              *expr
}

type instruction struct {
	head         *flowHead
	test, result *expr
	checks       []*expr
	domain       *expr // leaving the nonnegative int model is not a Go panic
	writes       []flowWrite
	next, other  *instruction
}

type flowWrite struct {
	slot  int
	value *expr
}

type transition struct {
	test    *expr
	yes, no *transition
	to      *flowHead
	values  []*expr
	result  *expr
	outside bool
}

type jumps struct {
	parent     *jumps
	label      string
	exit, post *instruction
	head       *flowHead
}

// Keep the specialized induction engine for its existing fragment. A hint
// selects the general model even for a syntactically counted loop.
func (t *target) needsFlow() bool {
	needed := len(t.contract.Loops) > 0
	ast.Inspect(t.fn.Body, func(n ast.Node) bool {
		switch a := n.(type) {
		case *ast.LabeledStmt:
			needed = true
		case *ast.ForStmt:
			cond, comparison := ast.Unparen(a.Cond).(*ast.BinaryExpr)
			needed = needed || a.Init == nil || a.Post == nil || !comparison || (cond.Op != token.LSS && cond.Op != token.LEQ)
		case *ast.FuncLit:
			return false
		}
		return !needed
	})
	return needed
}

func (f *flow) add(name string, bits int, initial *expr) *expr {
	v := &expr{op: "slot", index: len(f.slots), bits: bits}
	f.slots = append(f.slots, v)
	f.names = append(f.names, name)
	f.initial = append(f.initial, initial)
	f.vars[name] = v
	return v
}

// Local variables live in separate slots from the immutable inputs in the
// theorem. Go's type checker validates scope and label legality first.
func (t *target) flowVars(inputs map[string]*expr) error {
	f := t.flow
	var locals []*ast.Ident
	var err error
	ast.Inspect(t.fn.Body, func(n ast.Node) bool {
		switch v := n.(type) {
		case *ast.LabeledStmt:
			f.labels[v.Label.Name] = &instruction{}
		case *ast.BranchStmt:
			if v.Tok == token.GOTO && t.info.Uses[v.Label].Pos() < v.Pos() {
				f.back[v.Label.Name] = true
			}
		case *ast.Ident:
			if _, ok := t.info.Defs[v].(*types.Var); ok && v.Name != "_" {
				locals = append(locals, v)
			}
		case *ast.IncDecStmt:
			f.written[ident(v.X)] = true
		case *ast.AssignStmt:
			for _, x := range v.Lhs {
				if id, ok := ast.Unparen(x).(*ast.Ident); ok && t.info.Defs[id] == nil {
					f.written[id.Name] = true
				}
			}
		case *ast.FuncLit:
			err = fmt.Errorf("function literals are unsupported in control flow")
			return false
		}
		return true
	})
	if err != nil {
		return err
	}
	for _, name := range t.names {
		v := inputs[name]
		if f.written[name] {
			f.add(name, v.bits, v)
		} else {
			f.vars[name] = v
		}
	}
	for _, id := range locals {
		name := id.Name
		if reserved(name) || t.aggregates[name] || f.vars[name] != nil {
			return fmt.Errorf("control flow needs distinct, unshadowed local names, got %s", name)
		}
		typ := t.info.Defs[id].Type().String()
		w, ok := widths[typ]
		if typ == "int" {
			w, ok = indexBits, true
		}
		if !ok {
			return fmt.Errorf("unsupported local type %s", typ)
		}
		f.add(name, w, zero(w))
	}
	return nil
}

func (t *target) flowHead(node *instruction, pos token.Pos, label string, parent *jumps) *flowHead {
	h := &flowHead{node: node, pos: pos, label: label}
	if parent != nil {
		h.parent = parent.head
	}
	node.head = h
	t.flow.heads = append(t.flow.heads, h)
	return h
}

func (t *target) flowBlock(body []ast.Stmt, next *instruction, j *jumps) (*instruction, error) {
	var err error
	for i := len(body) - 1; i >= 0; i-- {
		s := body[i]
		next, err = t.flowStmt(s, next, j, "")
		if err != nil {
			return nil, err
		}
	}
	return next, nil
}

func (t *target) flowStmt(s ast.Stmt, next *instruction, j *jumps, label string) (*instruction, error) {
	f := t.flow
	n := &instruction{next: next}
	var err error
	switch a := s.(type) {
	case nil, *ast.EmptyStmt:
		return next, nil
	case *ast.BlockStmt:
		return t.flowBlock(a.List, next, j)
	case *ast.LabeledStmt:
		l := f.labels[a.Label.Name]
		l.next, err = t.flowStmt(a.Stmt, next, j, a.Label.Name)
		if f.back[a.Label.Name] {
			// A back edge to a loop without initialization already
			// lands at its test, so no additional cut is necessary.
			if l.next != nil && l.next.head != nil && l.next.head.label == a.Label.Name {
				return l, err
			}
			t.flowHead(l, a.Pos(), a.Label.Name, j)
		}
		return l, err
	case *ast.BranchStmt:
		if a.Tok == token.GOTO {
			return f.labels[a.Label.Name], nil
		}
		for p := j; p != nil; p = p.parent {
			if a.Label != nil && a.Label.Name != p.label {
				continue
			}
			switch a.Tok {
			case token.BREAK:
				return p.exit, nil
			case token.CONTINUE:
				return p.post, nil
			}
		}
		return nil, fmt.Errorf("invalid jump %s", a.Tok)
	case *ast.ForStmt:
		h := t.flowHead(n, a.Pos(), label, j)
		if a.Cond == nil {
			n.test = boolean(true)
		} else {
			n.test, err = t.lowerExpr(a.Cond, f.vars, t.info)
		}
		if err != nil {
			return nil, err
		}
		h.condition = n.test
		n.checks, t.safety = t.safety, nil
		post, err := t.flowStmt(a.Post, n, j, "")
		if err != nil {
			return nil, err
		}
		n.other = next
		n.next, err = t.flowBlock(a.Body.List, post, &jumps{j, label, next, post, h})
		if err != nil {
			return nil, err
		}
		return t.flowStmt(a.Init, n, j, "")
	case *ast.RangeStmt:
		return t.flowRange(a, next, j, label)
	case *ast.IfStmt:
		n.test, err = t.lowerExpr(a.Cond, f.vars, t.info)
		if err != nil {
			return nil, err
		}
		n.checks, t.safety = t.safety, nil
		n.other, err = t.flowStmt(a.Else, next, j, "")
		if err != nil {
			return nil, err
		}
		n.next, err = t.flowBlock(a.Body.List, next, j)
		if err != nil {
			return nil, err
		}
		return t.flowStmt(a.Init, n, j, "")
	case *ast.ReturnStmt:
		if len(a.Results) != 1 {
			return nil, fmt.Errorf("expected a single result")
		}
		n.result, err = t.lowerExpr(a.Results[0], f.vars, t.info)
		n.next = nil
	case *ast.AssignStmt, *ast.IncDecStmt, *ast.DeclStmt:
		n.writes, err = t.flowAssign(s, n)
	default:
		return nil, fmt.Errorf("unsupported control flow statement %T", s)
	}
	n.checks, t.safety = t.safety, nil
	return n, err
}

func (t *target) flowRange(a *ast.RangeStmt, next *instruction, j *jumps, label string) (*instruction, error) {
	if a.Key != nil && a.Tok != token.DEFINE {
		return nil, fmt.Errorf("range requires fresh variables")
	}
	f := t.flow
	test := &instruction{other: next}
	h := t.flowHead(test, a.Pos(), label, j)
	seq := t.sequences[ident(a.X)]
	var end *expr
	var err error
	if seq != nil {
		end = seq.length
	} else {
		end, err = t.lowerExpr(a.X, f.vars, t.info)
		if err != nil {
			return nil, err
		}
	}
	init := &instruction{next: test, checks: t.safety}
	t.safety = nil
	// A Go range evaluates its bound once, including when a later
	// assignment changes a variable that appeared in the expression.
	if containsOp(end, "slot") {
		saved := f.add(fmt.Sprintf("#limit%d", len(f.slots)), end.bits, zero(end.bits))
		init.writes = append(init.writes, flowWrite{saved.index, end})
		end = saved
	}
	name := ident(a.Key)
	if name != "" && name != "_" {
		if f.written[name] {
			return nil, fmt.Errorf("cannot write range index %s", name)
		}
		h.index = f.vars[name]
	} else {
		h.index = f.add(fmt.Sprintf("#index%d", len(f.slots)), end.bits, zero(end.bits))
	}
	idx := h.index
	if idx == nil || idx.bits != end.bits || idx.bits <= 0 {
		return nil, fmt.Errorf("unsupported range type")
	}
	init.writes = append(init.writes, flowWrite{idx.index, zero(idx.bits)})
	test.test = node("<", 0, idx, end)
	h.condition = test.test
	// The range check implies the successor fits, including int indices.
	post := &instruction{next: test, writes: []flowWrite{{idx.index, node("+", idx.bits, idx, num(1, idx.bits))}}}
	test.next, err = t.flowBlock(a.Body.List, post, &jumps{j, label, next, post, h})
	if err != nil {
		return nil, err
	}
	if v := ident(a.Value); v != "" && v != "_" {
		if seq == nil {
			return nil, fmt.Errorf("expected a slice range")
		}
		read, err := t.observe(ident(a.X), idx, false)
		if err != nil {
			return nil, err
		}
		test.next = &instruction{writes: []flowWrite{{f.vars[v].index, read}}, next: test.next}
	}
	return init, nil
}

func (t *target) flowAssign(s ast.Stmt, n *instruction) ([]flowWrite, error) {
	var lhs, rhs []ast.Expr
	op := token.ASSIGN
	switch a := s.(type) {
	case *ast.DeclStmt:
		d, ok := a.Decl.(*ast.GenDecl)
		if !ok || d.Tok != token.VAR || len(d.Specs) != 1 {
			return nil, fmt.Errorf("expected a var declaration")
		}
		v := d.Specs[0].(*ast.ValueSpec)
		for _, id := range v.Names {
			lhs = append(lhs, id)
		}
		rhs = v.Values
	case *ast.IncDecStmt:
		lhs = []ast.Expr{a.X}
		op = a.Tok
	case *ast.AssignStmt:
		lhs, rhs, op = a.Lhs, a.Rhs, a.Tok
	}
	if len(rhs) > 0 && len(lhs) != len(rhs) {
		return nil, fmt.Errorf("expected one expression per assigned variable")
	}
	var out []flowWrite
	for i, left := range lhs {
		name := ident(left)
		x := t.flow.vars[name]
		if x == nil || x.op != "slot" {
			return nil, fmt.Errorf("expected writable scalar, got %q", name)
		}
		y := zero(x.bits)
		if len(rhs) > 0 {
			var err error
			y, err = t.lowerExpr(rhs[i], t.flow.vars, t.info)
			if err != nil {
				return nil, err
			}
			if x.bits != y.bits {
				return nil, fmt.Errorf("incompatible assignment to %s", name)
			}
		}
		switch op {
		case token.ASSIGN, token.DEFINE:
		case token.INC, token.DEC, token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN, token.QUO_ASSIGN, token.REM_ASSIGN:
			symbol := op.String()[:1]
			if op == token.INC || op == token.DEC {
				y = num(1, x.bits)
			}
			if x.bits == indexBits {
				if op != token.INC && op != token.DEC {
					return nil, fmt.Errorf("only unit changes of nonnegative int indices are supported")
				}
				if op == token.INC {
					n.domain = node("<", 0, x, num(1<<indexBits-1, indexBits))
				} else {
					n.domain = node(">", 0, x, zero(indexBits))
				}
			}
			if symbol == "/" || symbol == "%" {
				t.require(node("!=", 0, y, zero(y.bits)), false)
			}
			y = node(symbol, x.bits, x, y)
		default:
			return nil, fmt.Errorf("unsupported assignment %s", op)
		}
		out = append(out, flowWrite{x.index, y})
	}
	return out, nil
}
