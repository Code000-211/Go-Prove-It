package ldd

import (
	"fmt"
	"strings"
)

// A successful proof exhibits a finite run of the translated graph that
// ends at the specified value. Panic and return are different absorbing
// states. None of the candidate invariants appear in the theorem statement.
const flowRun = `
def GPI_run {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | k+1, s => GPI_run f k (f s)

`
const flowTotal = `
theorem GPI_total {α : Type} (f : α → α) (start goal : α) (P : α → Prop) (r : α → Nat)
    (base : start = goal ∨ P start)
    (step : ∀ s, P s → f s = goal ∨ P (f s) ∧ r (f s) < r s) :
    ∃ k, GPI_run f k start = goal := by
  have reach (k : Nat) : ∀ s, r s = k → P s → ∃ j, GPI_run f j s = goal := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s hk hs
      rcases step s hs with h | ⟨hp, hl⟩
      · exact ⟨1, h⟩
      · obtain ⟨j, hj⟩ := ih _ (hk ▸ hl : r (f s) < k) _ rfl hp
        exact ⟨j+1, hj⟩
  rcases base with h | h
  · exact ⟨0, h⟩
  · exact reach _ _ rfl h

`

func (r leanModel) transition(b *transition) string {
	if b.test != nil {
		return "(if " + r.term(b.test) + " then " + r.transition(b.yes) + " else " + r.transition(b.no) + ")"
	}
	if b.result != nil {
		return "(.done " + encodeState(r.term(b.result), b.result.bits) + ")"
	}
	if b.outside {
		return ".outside"
	}
	if b.to == nil {
		return ".panic"
	}
	var out strings.Builder
	fmt.Fprintf(&out, "(.p%d", b.to.id)
	for _, v := range b.values {
		out.WriteString(" " + encodeState(r.term(v), v.bits))
	}
	return out.String() + ")"
}

// Encode lexical order in one natural. Entering a child lowers the next
// digit. Completing an outer iteration must lower a more significant digit.
// This is only a candidate, even for an arbitrary cross-loop goto. Lean
// proves the strict comparison directly, without assuming digit bounds.
func (r leanModel) flowRank(f *flow, h *flowHead) string {
	if len(f.heads) == 1 || f.explicitRank {
		return r.term(h.measure)
	}
	var digits []string
	for p := h; p != nil; p = p.parent {
		digits = append([]string{fmt.Sprint(len(f.heads) - p.id), r.term(p.measure)}, digits...)
	}
	depth := 0
	for _, p := range f.heads {
		d := 0
		for ; p != nil; p = p.parent {
			d++
		}
		depth = max(depth, d)
	}
	for len(digits) < 2*depth {
		digits = append(digits, "(2 ^ 65 - 1)")
	}
	x := digits[0]
	for _, digit := range digits[1:] {
		x = "(" + x + " * (2 ^ 65) + " + digit + ")"
	}
	return x
}

func (r leanModel) flowDefinitions(out *strings.Builder, t *target, proof bool) {
	r.local = true
	r.inputs = strings.ReplaceAll(r.inputs, " x", " _x")
	f, p := t.flow, r.prefix
	var fields string
	for i := range f.slots {
		fields += fmt.Sprintf(" _v%d", i)
	}
	fmt.Fprintf(out, "inductive %s_State where\n  | done (value : Nat)\n  | panic\n  | outside\n", p)
	for _, h := range f.heads {
		fmt.Fprintf(out, "  | p%d", h.id)
		if fields != "" {
			fmt.Fprintf(out, " (%s : Nat)", strings.TrimSpace(fields))
		}
		out.WriteByte('\n')
	}
	out.WriteString("  deriving DecidableEq\n\n")
	fmt.Fprintf(out, "def %s_start%s : %s_State :=\n  %s\n\n", p, r.parameters, p, r.transition(f.start))
	fmt.Fprintf(out, "def %s_step%s : %s_State → %s_State\n", p, r.parameters, p, p)
	for _, h := range f.heads {
		fmt.Fprintf(out, "  | .p%d%s => %s\n", h.id, fields, r.transition(h.body))
	}
	out.WriteString("  | s => s\n")
	out.WriteString(strings.ReplaceAll(flowRun, "GPI", p))
	if !proof || len(f.heads) == 0 {
		return
	}
	fmt.Fprintf(out, "def %s_inv%s : %s_State → Prop\n", p, r.parameters, p)
	for _, h := range f.heads {
		inv := r.conjunction(h.invariant)
		if inv == "" {
			inv = "True"
		}
		fmt.Fprintf(out, "  | .p%d%s => %s\n", h.id, fields, inv)
	}
	out.WriteString("  | _ => False\n\n")
	fmt.Fprintf(out, "def %s_rank%s : %s_State → Nat\n", p, r.parameters, p)
	for _, h := range f.heads {
		fmt.Fprintf(out, "  | .p%d%s => %s\n", h.id, fields, r.flowRank(f, h))
	}
	out.WriteString("  | _ => 0\n")
	out.WriteString(strings.ReplaceAll(flowTotal, "GPI", p))
	if t.series != nil {
		// The index of a reference recurrence counts completed steps,
		// including when the Go loop counts down in machine arithmetic.
		fmt.Fprintf(out, `
theorem %s_down (n x m : Nat) (hx : x < m) (h0 : 0 < x) (hn : x ≤ n) :
    n - ((m+x-1)%%m) = n - x + 1 := by
  rw [Nat.add_sub_assoc h0, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  omega

`, p)
	}
	if r.uses(t, "gcd") {
		fmt.Fprintf(out, `
theorem %s_euclid (a b : Nat) : Nat.gcd b (a %% b) = Nat.gcd a b := by
  rw [Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]

`, p)
	}
}

// A case may finish at a result, a panic or a new cut. Apply rules
// individually so a path that needs only one of them stays warning-free.
func (r leanModel) simplifyFlow(out *strings.Builder, indent string, loop bool) {
	rules := []string{"reduceCtorEq", r.prefix + "_State.done.injEq", "false_or", "false_and", "or_false"}
	if loop {
		rules = append([]string{r.prefix + "_inv", r.prefix + "_rank"}, rules...)
	}
	for _, rule := range rules {
		fmt.Fprintf(out, "%sall_goals try simp only [%s]\n", indent, rule)
	}
}

func (r leanModel) proveFlow(out *strings.Builder, t *target) {
	p := r.prefix
	fmt.Fprintf(out, "    ∃ k, %s_run (%s_step%s) k (%s_start%s) = .done %s := by\n", p, p, r.inputs, p, r.inputs, encodeState(r.term(t.spec), t.spec.bits))
	for range t.specSafety {
		out.WriteString("  constructor\n  · first | omega | grind\n")
	}
	if len(t.flow.heads) == 0 {
		fmt.Fprintf(out, "  refine ⟨0, ?_⟩\n  simp only [%s_run, %s_start]\n  all_goals repeat' split\n  all_goals try simp only\n", p, p)
		r.simplifyFlow(out, "  ", false)
		out.WriteString("  all_goals first | omega | grind\n")
		return
	}
	fmt.Fprintf(out, "  apply %s_total _ _ _ (%s_inv%s) (%s_rank%s)\n", p, p, r.inputs, p, r.inputs)
	fmt.Fprintf(out, "  · simp only [%s_start]\n    all_goals repeat' split\n", p)
	r.simplifyFlow(out, "    ", true)
	r.flowUnfold(out, t)
	out.WriteString("    all_goals first | omega | grind\n")
	fmt.Fprintf(out, "  · intro s h\n    cases s <;> simp only [%s_inv] at h\n    all_goals try contradiction\n", p)
	if len(t.flow.slots) > 0 {
		out.WriteString("    all_goals rename_i")
		for i := range t.flow.slots {
			fmt.Fprintf(out, " _v%d", i)
		}
		out.WriteByte('\n')
	}
	fmt.Fprintf(out, "    all_goals simp only [%s_step]\n    all_goals repeat' split\n", p)
	r.simplifyFlow(out, "    ", true)
	r.remainderBounds(out, t.flow)
	if r.uses(t, "gcd") {
		fmt.Fprintf(out, "    all_goals try simp only [%s_euclid]\n    all_goals try grind [Nat.gcd_zero_right]\n", p)
	}
	out.WriteString(`    all_goals try omega
    all_goals try simp (disch := omega) only [Nat.mod_eq_of_lt]
    all_goals try simp only [Nat.mod_mul_mod]
    all_goals try simp only [Nat.mul_mod_mod]
    all_goals try simp only [Nat.mod_add_mod]
    all_goals try simp only [Nat.add_mod_mod]
    all_goals try simp only [Nat.mod_mul_mod]
    all_goals try simp only [Nat.mul_mod_mod]
`)
	r.flowUnfold(out, t)
	out.WriteString("    all_goals first | omega | grind [Nat.mod_mul_mod]\n")
}

func (r leanModel) flowUnfold(out *strings.Builder, t *target) {
	if t.series != nil {
		out.WriteString("    all_goals try simp only [Nat.sub_self]\n")
		fmt.Fprintf(out, "    all_goals try simp (disch := omega) only [%s_down]\n", r.prefix)
		fmt.Fprintf(out, "    all_goals try simp only [%s_ref] at *\n    all_goals try simp only [Nat.mul_add]\n    all_goals try simp only [Nat.mul_one]\n", r.prefix)
	}
	for _, name := range []string{"factorial", "sum"} {
		if r.uses(t, name) {
			fmt.Fprintf(out, "    all_goals try simp only [%s_%s] at *\n", r.prefix, name)
		}
	}
	if r.uses(t, "sumPowers") {
		fmt.Fprintf(out, "    all_goals try simp only [Nat.zero_sub]\n    all_goals try simp (disch := decide) only [%s_powerPrev]\n    all_goals try simp only [%s_powers]\n", r.prefix, r.prefix)
	}
	if containsOp(t.spec, "pow") {
		out.WriteString("    all_goals try simp only [Nat.pow_succ]\n")
	}
}

// Instantiate the strict remainder bound only where the path proves a
// positive divisor. The zero case stays a separate panic edge.
func (r leanModel) remainderBounds(out *strings.Builder, f *flow) {
	seen := map[*expr]bool{}
	var visit func(*expr)
	visit = func(e *expr) {
		if seen[e] {
			return
		}
		seen[e] = true
		if e.op == "%" && e.args[1].op == "slot" {
			fmt.Fprintf(out, "    all_goals try have _rem%d := Nat.mod_lt %s (show 0 < %s by omega)\n", len(seen), r.term(e.args[0]), r.term(e.args[1]))
		}
		for _, x := range e.args {
			visit(x)
		}
	}
	f.expressions(visit)
}
