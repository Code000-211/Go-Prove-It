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
	previous                   string
	local                      bool
	arity                      int
	replace                    bool
	count                      int
}

func (t *target) model(prefix string) leanModel {
	r := leanModel{prefix: prefix, sequences: t.orderedSequences()}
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

func (r leanModel) name(f *expr) string           { return fmt.Sprintf("%s_run%d", r.prefix, f.group) }
func (r leanModel) call(f *expr, n string) string { return "(" + r.name(f) + r.inputs + " " + n + ")" }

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
	if e.op == op {
		return true
	}
	for _, a := range e.args {
		if containsOp(a, op) {
			return true
		}
	}
	return false
}

func (r leanModel) definitions(out *strings.Builder, t *target) {
	// Recurrence parameters can be unused, e.g. a loop overwriting the
	// accumulator. Keep the public theorem and diagnostic names unchanged.
	r.local = true
	r.inputs = strings.ReplaceAll(r.inputs, " x", " _x")
	if containsOp(t.spec, "sum") {
		fmt.Fprintf(out, "def %s_sum (xs : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => %s_sum xs i + xs i\n\n", r.prefix, r.prefix)
	}
	if t.needsTriangle() {
		out.WriteString(strings.ReplaceAll(triangleStep, "gpiINDEX", r.prefix))
		fmt.Fprintf(out, `
theorem %s_prev (k : Nat) :
    k * (k + 1) / 2 = (k - 1) * (k - 1 + 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ j => exact %s_step j

`, r.prefix, r.prefix)
	}
	for _, f := range t.folds {
		n := (len(f.args) - 1) / 2
		r.previous, r.arity = r.call(f, "_i"), n
		fmt.Fprintf(out, "def %s%s : Nat → %sNat\n", r.name(f), r.parameters, strings.Repeat("Nat × ", n-1))
		fmt.Fprintf(out, "  | 0 => %s\n  | _i + 1 => %s\n\n", r.state(f.args[1:n+1]), r.state(f.args[n+1:]))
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
	if old.op != "prev" || old.index != index {
		return nil
	}
	var amount *expr
	switch inc.op {
	case "lit":
		amount = node("*", -1, inc, k)
	case "iter":
		amount = node("triangle", -1, node("-", -1, k, num(1, -1)))
	default:
		return nil
	}
	return &expr{op: "wrap", index: step.bits, bits: step.bits, args: []*expr{node("+", -1, f.args[1+index], amount)}}
}

func (t *target) needsTriangle() bool {
	if len(t.folds) == 0 {
		return false
	}
	if containsOp(t.spec, "triangle") {
		return true
	}
	for _, f := range t.folds {
		for i := 0; i < (len(f.args)-1)/2; i++ {
			if p := f.progress(i, node("prefix", -1)); p != nil && containsOp(p, "triangle") {
				return true
			}
		}
	}
	return false
}

// Propose an invariant for each state component. For a directly returned
// recurrence, specialize the contract to a prefix. A fixed traversal or an
// intermediate accumulator may instead need a closed form. None of these
// candidates enter the theorem as assumptions.
func (r leanModel) candidates(t *target, f *expr) string {
	count := f.args[0]
	n := (len(f.args) - 1) / 2
	terms := make([]string, n)
	for i, base := range f.args[1 : n+1] {
		step := f.args[n+1+i]
		if p := f.progress(i, node("prefix", -1)); p != nil {
			terms[i] = r.term(p)
			continue
		}
		if count.op == "var" && t.impl.op == "fold" && t.impl.group == f.group && t.impl.index == i {
			prefix := r
			prefix.count, prefix.replace = count.index, true
			terms[i] = encodeState(prefix.term(t.spec), base.bits)
			continue
		}
		start := r.term(base)
		terms[i] = encodeState(start, base.bits)
		if step.op == "+" {
			a, b := step.args[0], step.args[1]
			if b.op == "prev" {
				a, b = b, a
			}
			if a.op == "prev" && a.index == i && !containsOp(b, "iter") && !containsOp(b, "prev") {
				terms[i] = fmt.Sprintf("((%s + %s * _k) %% (2 ^ %d))", start, r.term(b), base.bits)
			}
		}
	}
	return tuple(terms)
}

func (t *target) upper(count *expr) string {
	if count.op == "lit" {
		return count.value
	}
	name := t.names[count.index]
	if count.bits == indexBits && strings.HasPrefix(name, "len(") {
		name = name[4 : len(name)-1]
	}
	m, ok := t.contract.Max[name]
	if !ok {
		m = uint64(1)<<count.bits - 1
	}
	return fmt.Sprint(m)
}

func (r leanModel) prove(out *strings.Builder, t *target) {
	triangle := t.needsTriangle()
	for _, f := range t.folds {
		name, n := r.name(f), r.term(f.args[0])
		inv := r.candidates(t, f)
		fmt.Fprintf(out, "  have inv%d (_k : Nat) (_hk : _k ≤ %s) : %s = %s := by\n", f.group, n, r.call(f, "_k"), inv)
		out.WriteString("    induction _k with\n")
		fmt.Fprintf(out, "    | zero =>\n      rw [%s]\n", name)
		if strings.Contains(inv, "_sum ") {
			fmt.Fprintf(out, "      try rw [%s_sum]\n", r.prefix)
		}
		out.WriteString("      all_goals first | omega | grind +verbose\n")
		out.WriteString("    | succ k ih =>\n")
		fmt.Fprintf(out, "      rw [%s]\n", name)
		if containsOpInSteps(f, "prev") {
			out.WriteString("      try rw [ih (by omega)]\n")
		}
		if strings.Contains(inv, "_sum ") {
			fmt.Fprintf(out, "      try rw [%s_sum]\n", r.prefix)
		}
		if triangle {
			fmt.Fprintf(out, "      have _next := %s_step k\n      have _prior := %s_prev k\n", r.prefix, r.prefix)
			maxValue := t.upper(f.args[0])
			fmt.Fprintf(out, "      have _product : k * (k + 1) ≤ %s * %s := Nat.mul_le_mul (by omega) (by omega)\n", maxValue, maxValue)
		}
		out.WriteString("      all_goals first | omega | grind +verbose\n")
		if triangle {
			m := t.upper(f.args[0])
			fmt.Fprintf(out, "  have _prior%d := %s_prev %s\n", f.group, r.prefix, n)
			fmt.Fprintf(out, "  have _total%d : %s * (%s + 1) ≤ %s * (%s + 1) := Nat.mul_le_mul (by omega) (by omega)\n", f.group, n, n, m, m)
		}
		fmt.Fprintf(out, "  have _end%d := inv%d %s (Nat.le_refl _)\n", f.group, f.group, n)
	}
	for i := len(t.folds) - 1; i >= 0; i-- {
		fmt.Fprintf(out, "  all_goals try rw [_end%d]\n", i)
	}
	out.WriteString("  all_goals first | omega | grind +verbose\n")
}

func containsOpInSteps(f *expr, op string) bool {
	for _, step := range f.args[(len(f.args)+1)/2:] {
		if containsOp(step, op) {
			return true
		}
	}
	return false
}
