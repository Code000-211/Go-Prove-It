package ldd

import (
	"fmt"
	"strings"
)

// All generated functions receive the original scalar inputs and immutable
// slice contents. The last argument counts completed iterations. Separate
// definitions keep the theorem independent of the magnitude of the bound.
type leanModel struct {
	prefix, parameters, inputs string
	sequences                  []*sequence
	previous                   []string
	candidates                 [][]*expr
	local                      bool
	replace                    bool
	count                      int
}

func (t *target) model(prefix string) leanModel {
	r := leanModel{prefix: prefix, sequences: t.orderedSequences(), candidates: inferInvariants(t.folds)}
	for i := range t.names {
		r.parameters += fmt.Sprintf(" (_x%d : Nat)", i)
		r.inputs += fmt.Sprintf(" x%d", i)
	}
	for _, s := range r.sequences {
		i := s.length.index
		r.parameters += fmt.Sprintf(" (_xs%d : Nat → Nat)", i)
		r.inputs += fmt.Sprintf(" _xs%d", i)
	}
	return r
}

func (r leanModel) name(f *expr) string { return fmt.Sprintf("%s_run%d", r.prefix, f.group) }
func counter(d int) string              { return fmt.Sprintf("_i%d", d) }
func stateType(n int) string            { return strings.Repeat("Nat × ", n-1) + "Nat" }

// Lambda-lift the enclosing loop counters and states. Inner definitions
// are independent of any particular invocation, including the first one.
func (r leanModel) context(f *expr) (leanModel, string) {
	r.previous = make([]string, f.depth())
	var args string
	for s := f.scope; s != nil && s.parent != nil; s = s.parent {
		d := s.parent.depth
		r.previous[d] = fmt.Sprintf("_s%d", d)
		args = fmt.Sprintf(" (%s : Nat) (%s : %s)", counter(d), r.previous[d], stateType(s.parent.arity)) + args
	}
	return r, args
}

func (r leanModel) call(f *expr, n string) string {
	args := r.inputs
	for d, prev := range r.previous[:f.depth()] {
		args += " " + counter(d) + " " + prev
	}
	return "(" + r.name(f) + args + " " + n + ")"
}

func (r leanModel) step(f *expr) leanModel {
	d := f.depth()
	r.previous = append(r.previous[:d:d], r.call(f, counter(d)))
	return r
}

func projection(state string, n int, e *expr) string {
	if n > 1 {
		state += strings.Repeat(".2", e.index)
		if e.index < n-1 {
			state += ".1"
		}
	}
	if e.bits == 0 {
		return "(" + state + " = 1)"
	}
	return state
}

func tuple(values []string) string {
	if len(values) == 1 {
		return values[0]
	}
	return "(" + strings.Join(values, ", ") + ")"
}

func encodeState(x string, bits int) string {
	if bits == 0 {
		return "(if " + x + " then 1 else 0)"
	}
	return x
}

func (r leanModel) state(es []*expr) string {
	values := make([]string, len(es))
	for i, e := range es {
		values[i] = encodeState(r.term(e), e.bits)
	}
	return tuple(values)
}

func containsOp(e *expr, op string) bool {
	seen := map[int]bool{}
	var visit func(*expr) bool
	visit = func(x *expr) bool {
		if x.op == op {
			return true
		}
		if x.op == "fold" {
			if seen[x.group] {
				return false
			}
			seen[x.group] = true
		}
		for _, a := range x.args {
			if visit(a) {
				return true
			}
		}
		return false
	}
	return visit(e)
}

func (r leanModel) definitions(out *strings.Builder, t *target) {
	// Recurrence parameters can be unused, e.g. a loop overwriting the
	// accumulator. Keep the public theorem and diagnostic names unchanged.
	r.local = true
	r.inputs = strings.ReplaceAll(r.inputs, " x", " _x")
	if r.uses(t, "find") {
		out.WriteString(strings.ReplaceAll(searchProof, "gpiINDEX", r.prefix))
	}
	if r.uses(t, "factorial") {
		fmt.Fprintf(out, "def %s_factorial : Nat → Nat\n  | 0 => 1\n  | k + 1 => %s_factorial k * (k + 1)\n\n", r.prefix, r.prefix)
	}
	if r.uses(t, "sum") {
		fmt.Fprintf(out, "def %s_sum (xs : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => %s_sum xs i + xs i\n\n", r.prefix, r.prefix)
	}
	if r.uses(t, "sumPowers") {
		out.WriteString(strings.ReplaceAll(powerSumProof, "GPI", r.prefix))
	}
	r.defineSeries(out, t.series)
	if len(t.folds) > 0 {
		r.lemmas(out, t)
	}
	for _, f := range t.folds {
		n := (len(f.args) - 1) / 2
		inner, binders := r.context(f)
		step := inner.step(f)
		fmt.Fprintf(out, "def %s%s%s : Nat → %s\n", r.name(f), r.parameters, binders, stateType(n))
		fmt.Fprintf(out, "  | 0 => %s\n  | %s + 1 => %s\n\n", inner.state(f.args[1:n+1]), counter(f.depth()), step.state(f.args[n+1:]))
	}
}

// A closed form for a constant or index increment is only a proposal.
// The Lean proof checks it against the actual step. It also lets witness
// search evaluate a simple addition at a full-width machine boundary.
func (f *expr) progress(index int, k *expr) *expr {
	n := (len(f.args) - 1) / 2
	step := f.args[n+1+index]
	if step.op != "+" {
		return nil
	}
	old, inc := step.args[0], step.args[1]
	if inc.op == "prev" {
		old, inc = inc, old
	}
	if old.op != "prev" || old.index != index || old.depth() != f.depth() {
		return nil
	}
	var amount *expr
	switch inc.op {
	case "lit":
		amount = node("*", -1, inc, k)
	case "iter":
		if inc.depth() != f.depth() {
			return nil
		}
		amount = node("triangle", -1, node("-", -1, k, num(1, -1)))
	default:
		return nil
	}
	return &expr{op: "wrap", index: step.bits, bits: step.bits, args: []*expr{node("+", -1, f.args[1+index], amount)}}
}

func (r leanModel) uses(t *target, op string) bool {
	if t.series != nil {
		for _, list := range [][]*expr{t.series.base, t.series.step} {
			for _, v := range list {
				if containsOp(v, op) {
					return true
				}
			}
		}
	}
	if t.flow != nil {
		for _, h := range t.flow.heads {
			for _, v := range h.invariant {
				if containsOp(v, op) {
					return true
				}
			}
			if h.measure != nil && containsOp(h.measure, op) {
				return true
			}
		}
	}
	if containsOp(t.spec, op) {
		return true
	}
	for _, state := range r.candidates {
		for _, v := range state {
			if v != nil && containsOp(v, op) {
				return true
			}
		}
	}
	return false
}

// Candidate equalities are goals in Lean, never hypotheses. When no
// additive summary fits, try the contract specialized to a prefix for
// the returned scalar and the unchanged initial value for other state.
func (r leanModel) invariant(t *target, f *expr) string {
	count := f.args[0]
	n := (len(f.args) - 1) / 2
	terms := make([]string, n)
	for i, base := range f.args[1 : n+1] {
		if p := r.candidates[f.group][i]; p != nil {
			terms[i] = encodeState(r.term(p), base.bits)
		} else if count.op == "var" && t.impl.op == "fold" && t.impl.group == f.group && t.impl.index == i {
			prefix := r
			prefix.count, prefix.replace = count.index, true
			terms[i] = encodeState(prefix.term(t.spec), base.bits)
		} else {
			terms[i] = encodeState(r.term(base), base.bits)
		}
	}
	return tuple(terms)
}

func (t *target) upper(count *expr) string {
	if count.op == "lit" {
		return count.value
	}
	name := t.names[count.index]
	if strings.HasPrefix(name, "len(") {
		name = name[4 : len(name)-1]
	}
	m, ok := t.contract.Max[name]
	if !ok {
		m = uint64(1)<<t.widths[count.index] - 1
	}
	return fmt.Sprint(m)
}

// A rectangular traversal may fit in the result word even though its
// invariant includes a modulus. Prove product bounds from input widths
// and reviewed maxima, starting with the innermost products.
func (r leanModel) productFacts(out *strings.Builder, t *target) {
	tri := r.uses(t, "triangle")
	next := 0
	var visit func(*expr) string
	visit = func(e *expr) string {
		switch e.op {
		case "var", "lit":
			return t.upper(e)
		case "triangle":
			x := e.args[0]
			visit(x)
			if x.op == "*" {
				fmt.Fprintf(out, "  have _grid%d := %s_grid %s %s\n", next, r.prefix, r.term(x.args[0]), r.term(x.args[1]))
			}
		case "*":
			x, y := e.args[0], e.args[1]
			a, b := visit(x), visit(y)
			next++
			if tri && r.term(x) == r.term(y) {
				fmt.Fprintf(out, "  have _square%d := %s_square %s\n", next, r.prefix, r.term(x))
			}
			if a != "" && b != "" {
				limit := "(" + a + " * " + b + ")"
				fmt.Fprintf(out, "  have _area%d : %s ≤ %s := Nat.mul_le_mul (by omega) (by omega)\n", next, r.term(e), limit)
				return limit
			}
		default:
			for _, a := range e.args {
				visit(a)
			}
		}
		return ""
	}
	visit(t.spec)
}

func (r leanModel) prove(out *strings.Builder, t *target) {
	// Children precede their parents. Each inner invariant is proved once
	// for arbitrary outer state, then instantiated inside the parent step.
	for _, f := range t.folds {
		inner, binders := r.context(f)
		inner.proveFold(out, t, f, binders)
	}
	if len(t.folds) > 0 {
		r.sumBounds(out, t)
	}
	if len(t.folds) > 0 && containsOp(t.spec, "*") {
		r.productFacts(out, t)
	}
	for i := len(t.folds) - 1; i >= 0; i-- {
		if t.folds[i].depth() == 0 {
			fmt.Fprintf(out, "  all_goals try rw [_end%d]\n", i)
		}
	}
	if containsOp(t.spec, "if") && len(t.folds) > 0 {
		out.WriteString("  all_goals first | omega | (split <;> grind +verbose) | grind +verbose\n")
	} else {
		out.WriteString("  all_goals first | omega | grind +verbose\n")
	}
}

// The prefix functions in a candidate are recursive on its length.
// Unfold one equation in both the base and the successor case.
func (r leanModel) unfoldPrefix(out *strings.Builder, inv string) {
	for _, op := range []string{"find", "factorial", "sum"} {
		name := r.prefix + "_" + op
		if strings.Contains(inv, name+" ") {
			fmt.Fprintf(out, "      all_goals try rw [%s]\n", name)
		}
	}
}

func (r leanModel) proveFold(out *strings.Builder, t *target, f *expr, binders string) {
	inv := r.invariant(t, f)
	name, n := r.name(f), r.term(f.args[0])
	hypotheses := " (_hk : _k ≤ " + n + ")"
	if f.depth() > 0 {
		// Inner summaries hold for any number of steps. Starting words
		// must fit their types. Rewriting generates those obligations at
		// every call site, after the enclosing induction hypothesis.
		hypotheses = ""
		for i, base := range f.args[1 : (len(f.args)+1)/2] {
			if base.bits > 0 && base.op != "lit" && r.candidates[f.group][i] != nil {
				hypotheses += fmt.Sprintf(" (_start%d : %s < 2 ^ %d)", i, r.term(base), base.bits)
			}
		}
	}
	fmt.Fprintf(out, "  have inv%d%s (_k : Nat)%s : %s = %s := by\n", f.group, binders, hypotheses, r.call(f, "_k"), inv)
	out.WriteString("    induction _k with\n")
	fmt.Fprintf(out, "    | zero =>\n      rw [%s]\n", name)
	r.unfoldPrefix(out, inv)
	if r.uses(t, "sumPowers") {
		fmt.Fprintf(out, "      all_goals try simp only [Nat.zero_sub]\n      all_goals try simp only [%s_powers]\n", r.prefix)
	}
	out.WriteString("      all_goals first | omega | grind +verbose\n")
	out.WriteString("    | succ k ih =>\n")
	fmt.Fprintf(out, "      rw [%s]\n", name)
	if containsOpInSteps(f, "prev") {
		if f.depth() == 0 {
			out.WriteString("      all_goals try rw [ih (by omega)]\n")
		} else {
			out.WriteString("      all_goals try rw [ih]\n")
		}
	}
	for j := f.group - 1; j >= 0; j-- {
		child := t.folds[j]
		if child.scope != nil && child.scope.parent == f.scope {
			fmt.Fprintf(out, "      all_goals try rw [inv%d]\n", child.group)
		}
	}
	r.searchFacts(out, f, "k")
	r.unfoldPrefix(out, inv)
	if r.uses(t, "sumPowers") {
		out.WriteString("      all_goals try simp (disch := omega) only [Nat.mod_eq_of_lt]\n      all_goals try simp only [Nat.mod_mul_mod]\n      all_goals try simp only [Nat.mul_mod_mod]\n")
		fmt.Fprintf(out, "      all_goals try simp (disch := decide) only [%s_powerPrev]\n      all_goals try simp only [%s_powers]\n", r.prefix, r.prefix)
	}
	if r.uses(t, "sumSquares") {
		fmt.Fprintf(out, "      all_goals have _sqNext := %s_squaresStep k\n      all_goals have _sqPrior := %s_squaresPrev k\n", r.prefix, r.prefix)
	}
	if r.uses(t, "sumCubes") {
		fmt.Fprintf(out, "      all_goals have _cuNext := %s_cubeStep k\n      all_goals have _cuPrior := %s_cubePrev k\n", r.prefix, r.prefix)
	}
	if r.uses(t, "pow") {
		out.WriteString(`      all_goals try rw [Nat.pow_succ _ k]
      all_goals try rw [Nat.pow_mul _ (_ ^ k)]
      all_goals try rw [Nat.pow_two (_ ^ (_ ^ k))]
      all_goals try simp only [← Nat.mul_mod]
`)
	}
	if containsOp(t.impl, "%") && containsOpInSteps(f, "%") {
		fmt.Fprintf(out, "      all_goals have _odd := %s_oddStep k\n", r.prefix)
	}
	if containsOpInSteps(f, "*") {
		out.WriteString(`      all_goals try simp only
      all_goals try simp only [Nat.mod_add_mod]
      all_goals try simp only [Nat.mod_mul_mod]
      all_goals try simp only [Nat.mul_mod_mod]
      all_goals try simp only [Nat.mod_mul_mod]
      all_goals try simp only [Nat.mod_add_mod]
      all_goals try simp only [Nat.add_mod_mod]
      all_goals try simp only [Prod.mk.injEq]
`)
	}
	tri := r.uses(t, "triangle")
	if tri {
		fmt.Fprintf(out, "      all_goals have _next := %s_step k\n      all_goals have _prior := %s_prev k\n", r.prefix, r.prefix)
		if containsOpInSteps(f, "if") {
			fmt.Fprintf(out, "      all_goals have _earlier := %s_prev (k-1)\n", r.prefix)
		}
		if f.depth() == 0 {
			m := t.upper(f.args[0])
			fmt.Fprintf(out, "      all_goals have _product : k * (k + 1) ≤ %s * %s := Nat.mul_le_mul (by omega) (by omega)\n", m, m)
		}
	}
	if strings.Contains(inv, "(min ") {
		fmt.Fprintf(out, "      all_goals try rw [%s_clip k]\n", r.prefix)
		if tri {
			fmt.Fprintf(out, "      all_goals try rw [%s_cap k]\n", r.prefix)
		}
	}
	if tri && containsOp(t.spec, "*") {
		r.normalizeProducts(out, f)
	}
	// A nested exit can depend on a fixed condition in this
	// induction, such as whether the inner range contains a column.
	if guard := r.exitGuard(f); guard != nil {
		fmt.Fprintf(out, "      all_goals try omega\n      all_goals by_cases _reached : %s\n      all_goals try simp [*]\n", r.term(guard))
	}
	out.WriteString("      all_goals first | omega | grind +verbose\n")
	if f.depth() > 0 {
		return
	}
	if tri {
		m := t.upper(f.args[0])
		fmt.Fprintf(out, "  have _prior%d := %s_prev %s\n", f.group, r.prefix, n)
		fmt.Fprintf(out, "  have _total%d : %s * (%s + 1) ≤ %s * (%s + 1) := Nat.mul_le_mul (by omega) (by omega)\n", f.group, n, n, m, m)
	}
	r.searchFacts(out, f, n)
	fmt.Fprintf(out, "  have _end%d := inv%d %s (Nat.le_refl _)\n", f.group, f.group, n)
}

func containsOpInSteps(f *expr, op string) bool {
	for _, step := range f.args[(len(f.args)+1)/2:] {
		if containsOp(step, op) {
			return true
		}
	}
	return false
}

func (r leanModel) exitGuard(f *expr) *expr {
	if f.scope == nil || f.scope.control == nil {
		return nil
	}
	c := f.scope.control
	if c.breakIndex >= 0 && c.returnIndex >= 0 {
		return nil
	}
	seen := r.candidates[f.group][max(c.returnIndex, c.breakIndex)]
	if seen != nil && seen.op == "if" && !containsOp(seen.args[0], "prefix") {
		return seen.args[0]
	}
	return nil
}
