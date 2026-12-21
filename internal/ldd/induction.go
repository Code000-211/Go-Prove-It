package ldd

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
)

// These specialized proofs match the entire body of
// the isolated, typed function before generic recurrence lowering.
func (t *target) inductionProof() (string, bool) {
	fn, ok := t.info.Defs[t.fn.Name].(*types.Func)
	if !ok || t.info.Uses == nil || strings.Contains(t.contract.Expect, "//") || strings.Contains(t.contract.Expect, "/*") {
		return "", false
	}
	sig := fn.Type().(*types.Signature)
	if sig.Params().Len() != 1 || sig.Results().Len() != 1 {
		return "", false
	}
	word := sig.Results().At(0).Type()
	bits := widths[word.String()]
	if bits == 0 {
		return "", false
	}
	arg := sig.Params().At(0)
	spec, err := parser.ParseExpr(t.contract.Expect)
	if err != nil {
		return "", false
	}
	m := foldMatch{info: t.info, fn: fn, arg: arg, word: word}
	loop, rec := stepsLoopProof, stepsRecProof
	switch a := arg.Type().(type) {
	case *types.Slice:
		if !types.Identical(a.Elem(), word) || !wrappedFold(spec, bits, "sum", arg.Name()) {
			return "", false
		}
		m.slice = true
		loop, rec = sumLoopProof, sumRecProof
	default:
		if !types.Identical(a, word) {
			return "", false
		}
		if wrappedFold(spec, bits, "triangle", arg.Name()) {
			loop, rec = triangleStep+triangleLoopProof, triangleStep+triangleRecProof
		} else if id, ok := ast.Unparen(spec).(*ast.Ident); ok && id.Name == arg.Name() {
			m.steps = true
		} else {
			return "", false
		}
	}
	var proof string
	switch body := t.fn.Body.List; {
	case len(body) == 3 && m.loop(body):
		proof = loop
	case len(body) == 2 && m.recursion(body):
		proof = rec
	default:
		return "", false
	}
	// These exact shapes prove a stronger statement than a restricted
	// contract needs. Keep any reviewed bound visible in the theorem.
	if limit, ok := t.contract.Max[arg.Name()]; ok {
		name, binder := "n", "(n : Nat)"
		if m.slice {
			name, binder = "xs.length", "(xs : List Nat)"
		}
		before, goal, _ := strings.Cut(proof, "theorem gpiINDEX ")
		goal = strings.Replace(goal, binder, fmt.Sprintf("%s (_limit : %s ≤ %d)", binder, name, limit), 1)
		goal = strings.Replace(goal, ":= by\n", ":= by\n  clear _limit\n", 1)
		proof = before + "theorem gpiINDEX " + goal
	}
	// Only numeric bounds, the word width and fixed templates enter Lean.
	return strings.ReplaceAll(proof, "MOD", fmt.Sprintf("(2 ^ %d)", bits)) + "#print axioms gpiINDEX\n", true
}

func wrappedFold(e ast.Expr, bits int, op, arg string) bool {
	for _, name := range []string{fmt.Sprintf("wrap%d", bits), op} {
		c, ok := ast.Unparen(e).(*ast.CallExpr)
		if !ok || len(c.Args) != 1 || c.Ellipsis.IsValid() {
			return false
		}
		id, ok := ast.Unparen(c.Fun).(*ast.Ident)
		if !ok || id.Name != name {
			return false
		}
		e = c.Args[0]
	}
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && id.Name == arg
}

type foldMatch struct {
	info         *types.Info
	fn           *types.Func
	arg          *types.Var
	word         types.Type
	slice, steps bool
}

func (m foldMatch) use(e ast.Expr, obj types.Object) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && obj != nil && m.info.Uses[id] == obj
}

func (m foldMatch) call(e ast.Expr, obj types.Object) ast.Expr {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || c.Ellipsis.IsValid() || !m.use(c.Fun, obj) {
		return nil
	}
	return ast.Unparen(c.Args[0])
}

func foldInt(e ast.Expr, n string) bool {
	lit, ok := ast.Unparen(e).(*ast.BasicLit)
	return ok && lit.Kind == token.INT && lit.Value == n
}

func foldReturn(s ast.Stmt) ast.Expr {
	if r, ok := s.(*ast.ReturnStmt); ok && len(r.Results) == 1 {
		return ast.Unparen(r.Results[0])
	}
	return nil
}

// var acc uint32, var acc uint32 = 0, or acc := uint32(0).
func (m foldMatch) accumulator(stmt ast.Stmt) types.Object {
	var id *ast.Ident
	var init ast.Expr
	switch s := stmt.(type) {
	case *ast.DeclStmt:
		d, ok := s.Decl.(*ast.GenDecl)
		if !ok || d.Tok != token.VAR || len(d.Specs) != 1 {
			return nil
		}
		v := d.Specs[0].(*ast.ValueSpec)
		if len(v.Names) != 1 || len(v.Values) > 1 {
			return nil
		}
		id = v.Names[0]
		if len(v.Values) == 1 {
			init = v.Values[0]
		}
	case *ast.AssignStmt:
		if s.Tok != token.DEFINE || len(s.Lhs) != 1 || len(s.Rhs) != 1 {
			return nil
		}
		id, _ = s.Lhs[0].(*ast.Ident)
		init = s.Rhs[0]
	default:
		return nil
	}
	obj := m.info.Defs[id]
	if obj == nil || !types.Identical(obj.Type(), m.word) {
		return nil
	}
	if init != nil && !foldInt(init, "0") && !foldInt(m.call(init, types.Universe.Lookup(m.word.String())), "0") {
		return nil
	}
	return obj
}

// Each accepted traversal visits exactly xs[0] through xs[len(xs)-1].
// The counted variant increments an int only while it is below len(xs).
func (m foldMatch) sliceLoop(stmt ast.Stmt) (ast.Stmt, func(ast.Expr) bool) {
	var index types.Object
	var update ast.Stmt
	switch s := stmt.(type) {
	case *ast.RangeStmt:
		key, ok := s.Key.(*ast.Ident)
		if !ok || s.Tok != token.DEFINE || !m.use(s.X, m.arg) || len(s.Body.List) != 1 {
			return nil, nil
		}
		update = s.Body.List[0]
		if s.Value != nil {
			value, ok := s.Value.(*ast.Ident)
			if !ok || key.Name != "_" {
				return nil, nil
			}
			return update, func(e ast.Expr) bool { return m.use(e, m.info.Defs[value]) }
		}
		index = m.info.Defs[key]
	case *ast.ForStmt:
		init, ok := s.Init.(*ast.AssignStmt)
		if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 || !foldInt(init.Rhs[0], "0") {
			return nil, nil
		}
		id, _ := init.Lhs[0].(*ast.Ident)
		index = m.info.Defs[id]
		cond, ok := ast.Unparen(s.Cond).(*ast.BinaryExpr)
		if !ok || cond.Op != token.LSS || !m.use(cond.X, index) || !m.use(m.call(cond.Y, types.Universe.Lookup("len")), m.arg) {
			return nil, nil
		}
		post, ok := s.Post.(*ast.IncDecStmt)
		if !ok || post.Tok != token.INC || !m.use(post.X, index) || len(s.Body.List) != 1 {
			return nil, nil
		}
		update = s.Body.List[0]
	default:
		return nil, nil
	}
	return update, func(e ast.Expr) bool {
		read, ok := ast.Unparen(e).(*ast.IndexExpr)
		return ok && m.use(read.X, m.arg) && m.use(read.Index, index)
	}
}

func (m foldMatch) loop(body []ast.Stmt) bool {
	acc := m.accumulator(body[0])
	if !m.use(foldReturn(body[2]), acc) {
		return false
	}
	var update ast.Stmt
	value := func(e ast.Expr) bool {
		if m.steps {
			return foldInt(e, "1")
		}
		return m.use(e, m.arg)
	}
	if m.slice {
		update, value = m.sliceLoop(body[1])
		if update == nil {
			return false
		}
	} else {
		s, ok := body[1].(*ast.ForStmt)
		if !ok || s.Init != nil {
			return false
		}
		cond, ok := ast.Unparen(s.Cond).(*ast.BinaryExpr)
		if !ok || (cond.Op != token.GTR && cond.Op != token.NEQ) || !m.use(cond.X, m.arg) || !foldInt(cond.Y, "0") {
			return false
		}
		stmts, post := s.Body.List, s.Post
		if post == nil && len(stmts) == 2 {
			stmts, post = stmts[:1], stmts[1]
		}
		dec, ok := post.(*ast.IncDecStmt)
		if !ok || dec.Tok != token.DEC || !m.use(dec.X, m.arg) || len(stmts) != 1 {
			return false
		}
		update = stmts[0]
	}
	if inc, ok := update.(*ast.IncDecStmt); ok {
		return m.steps && inc.Tok == token.INC && m.use(inc.X, acc)
	}
	s, ok := update.(*ast.AssignStmt)
	if !ok || len(s.Lhs) != 1 || len(s.Rhs) != 1 || !m.use(s.Lhs[0], acc) {
		return false
	}
	if s.Tok == token.ADD_ASSIGN {
		return value(s.Rhs[0])
	}
	return s.Tok == token.ASSIGN && foldAddition(s.Rhs[0], func(e ast.Expr) bool { return m.use(e, acc) }, value)
}

func (m foldMatch) recursion(body []ast.Stmt) bool {
	s, ok := body[0].(*ast.IfStmt)
	if !ok || s.Init != nil || s.Else != nil || len(s.Body.List) != 1 || !foldInt(foldReturn(s.Body.List[0]), "0") {
		return false
	}
	guard, ok := ast.Unparen(s.Cond).(*ast.BinaryExpr)
	if !ok || guard.Op != token.EQL || !foldInt(guard.Y, "0") {
		return false
	}
	input := guard.X
	if m.slice {
		input = m.call(input, types.Universe.Lookup("len"))
	}
	if !m.use(input, m.arg) {
		return false
	}
	head := func(e ast.Expr) bool {
		if m.slice {
			v, ok := ast.Unparen(e).(*ast.IndexExpr)
			return ok && m.use(v.X, m.arg) && foldInt(v.Index, "0")
		}
		if m.steps {
			return foldInt(e, "1")
		}
		return m.use(e, m.arg)
	}
	tail := func(e ast.Expr) bool {
		arg := m.call(e, m.fn)
		if m.slice {
			v, ok := arg.(*ast.SliceExpr)
			return ok && m.use(v.X, m.arg) && foldInt(v.Low, "1") && v.High == nil && v.Max == nil && !v.Slice3
		}
		v, ok := arg.(*ast.BinaryExpr)
		return ok && v.Op == token.SUB && m.use(v.X, m.arg) && foldInt(v.Y, "1")
	}
	return foldAddition(foldReturn(body[1]), head, tail)
}

// Both operands are pure under the matched shapes. Addition commutes modulo 2^w.
func foldAddition(e ast.Expr, a, b func(ast.Expr) bool) bool {
	v, ok := ast.Unparen(e).(*ast.BinaryExpr)
	return ok && v.Op == token.ADD && (a(v.X) && b(v.Y) || a(v.Y) && b(v.X))
}

const sumLoopProof = `
theorem gpiINDEX (xs : List Nat) :
    xs.foldl (fun acc x => (acc + x) % MOD) 0 = xs.sum % MOD := by
  have aux (a : Nat) :
      xs.foldl (fun acc x => (acc + x) % MOD) (a % MOD) = (a + xs.sum) % MOD := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons, Nat.mod_add_mod, ih, Nat.add_assoc, List.sum_cons]
  simpa using aux 0
`

const sumRecProof = `
theorem gpiINDEX (xs : List Nat) :
    xs.foldr (fun x rest => (x + rest) % MOD) 0 = xs.sum % MOD := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.foldr_cons, ih, Nat.add_mod_mod, List.sum_cons]
`

const stepsRecProof = `
def gpiINDEX_go : Nat → Nat
  | 0 => 0
  | k + 1 => (gpiINDEX_go k + 1) % MOD

theorem gpiINDEX (n : Nat) (h : n < MOD) : gpiINDEX_go n = n := by
  suffices gpiINDEX_go n = n % MOD from this.trans (Nat.mod_eq_of_lt h)
  clear h
  induction n with
  | zero => simp [gpiINDEX_go]
  | succ k ih => rw [gpiINDEX_go, ih, Nat.mod_add_mod]
`

const stepsLoopProof = `
def gpiINDEX_go : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => gpiINDEX_go k ((acc + 1) % MOD)

theorem gpiINDEX (n : Nat) (h : n < MOD) : gpiINDEX_go n 0 = n := by
  have aux (a : Nat) : gpiINDEX_go n (a % MOD) = (a + n) % MOD := by
    clear h
    induction n generalizing a with
    | zero => simp [gpiINDEX_go]
    | succ k ih => rw [gpiINDEX_go, Nat.mod_add_mod, ih, Nat.add_assoc, Nat.add_comm 1 k]
  simpa [Nat.mod_eq_of_lt h] using aux 0
`

const triangleStep = `
theorem gpiINDEX_step (k : Nat) :
    (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [Nat.mul_succ (k+1), Nat.succ_mul k (k+1), Nat.add_assoc, ← Nat.mul_two,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
`

const triangleRecProof = `
def gpiINDEX_go : Nat → Nat
  | 0 => 0
  | k + 1 => (gpiINDEX_go k + (k + 1)) % MOD

theorem gpiINDEX (n : Nat) : gpiINDEX_go n = n * (n + 1) / 2 % MOD := by
  induction n with
  | zero => simp [gpiINDEX_go]
  | succ k ih => rw [gpiINDEX_go, ih, Nat.mod_add_mod, gpiINDEX_step]
`

const triangleLoopProof = `
def gpiINDEX_go : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => gpiINDEX_go k ((acc + (k + 1)) % MOD)

theorem gpiINDEX (n : Nat) : gpiINDEX_go n 0 = n * (n + 1) / 2 % MOD := by
  have aux (a : Nat) : gpiINDEX_go n (a % MOD) = (a + n * (n + 1) / 2) % MOD := by
    induction n generalizing a with
    | zero => simp [gpiINDEX_go]
    | succ k ih =>
        rw [gpiINDEX_go, Nat.mod_add_mod, ih, Nat.add_assoc, Nat.add_comm (k + 1), gpiINDEX_step]
  simpa using aux 0
`
