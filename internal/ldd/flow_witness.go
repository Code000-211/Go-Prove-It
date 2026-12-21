package ldd

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

const cycleResult = "nontermination"

type traceLength struct {
	steps, period int
}

// Replay the same compressed edges as the Lean step function. A repeated
// active state (including the program counter and every slot) is a finite
// certificate of divergence. Exhausting the diagnostic budget is not.
func (d *diagnostic) execute(f *flow) (string, traceLength) {
	seen := map[string]int{}
	b := f.start
	for steps := 0; d.left > 0; steps++ {
		d.left--
		for b.test != nil {
			ok := d.eval(b.test)
			if ok == nil {
				return "", traceLength{}
			}
			if ok.Sign() != 0 {
				b = b.yes
			} else {
				b = b.no
			}
		}
		if b.result != nil {
			x := d.eval(b.result)
			if x == nil {
				return "", traceLength{}
			}
			return formatValue(x, b.result.bits), traceLength{steps: steps}
		}
		if b.outside {
			return "", traceLength{}
		}
		if b.to == nil {
			return panicResult, traceLength{steps: steps}
		}
		key := strconv.Itoa(b.to.id)
		next := make([]*big.Int, len(b.values))
		for i, v := range b.values {
			next[i] = d.eval(v)
			if next[i] == nil {
				return "", traceLength{}
			}
			key += ":" + next[i].String()
		}
		if first, ok := seen[key]; ok {
			return cycleResult, traceLength{steps: first, period: steps - first}
		}
		seen[key] = steps
		d.slots = next
		if d.observe != nil {
			d.observe(b.to, next)
		}
		b = b.to.body
	}
	return "", traceLength{}
}

func (d *diagnostic) term(e *expr, count *big.Int) *big.Int {
	if !count.IsInt64() || count.Int64() > int64(d.left) {
		return nil
	}
	s := d.series
	state, next := make([]*big.Int, len(s.base)), make([]*big.Int, len(s.base))
	for i, b := range s.base {
		state[i] = d.eval(b)
		if state[i] == nil {
			return nil
		}
	}
	for i := int64(0); i < count.Int64(); i++ {
		d.ref, d.index = state, big.NewInt(i)
		for j, v := range s.step {
			next[j] = d.eval(v)
			if next[j] == nil || next[j].BitLen() > 65536 {
				return nil
			}
		}
		state, next = next, state
	}
	return state[e.index]
}

func (r leanModel) flowClaims(t *target, got, w string) []string {
	trace := t.flow.witness
	run := func(k int) string {
		return fmt.Sprintf("(witness_run (witness_step%s) %d (witness_start%s))", r.inputs, k, r.inputs)
	}
	end := run(trace.steps)
	switch got {
	case panicResult:
		return []string{end + " = .panic"}
	case cycleResult:
		return nil // the universally quantified claim is proved separately
	default:
		g := (&expr{op: "lit", value: got}).lean()
		return []string{end + " = .done " + encodeState(g, t.result), "¬ " + equal(g, w, t.result)}
	}
}

func (r leanModel) defineWitness(out *strings.Builder, t *target) {
	r.flowDefinitions(out, t, false)
	out.WriteString("def witness_live : witness_State → Bool\n  | .done _ | .panic | .outside => false\n")
	if len(t.flow.heads) > 0 {
		out.WriteString("  | _ => true\n")
	}
	out.WriteByte('\n')
}

// A positive period between identical active states rules out any finite
// return or panic. The kernel checks the two concrete states and the proof
// for all later times. Only the diagnostic search is bounded.
const cycleProof = `
theorem witness_cycle {α : Type} (f : α → α) (s : α) (live : α → Bool)
    (terminal : ∀ x, live x = false → f x = x)
    (i p : Nat) (hp : 0 < p) (active : live (witness_run f i s) = true)
    (same : witness_run f i s = witness_run f (i+p) s) :
    ∀ k, live (witness_run f k s) = true := by
  have add (a b : Nat) (x : α) :
      witness_run f (a+b) x = witness_run f b (witness_run f a x) := by
    induction a generalizing x with
    | zero => rw [Nat.zero_add, witness_run]
    | succ a ih => rw [Nat.succ_add, witness_run, ih, witness_run.eq_2]
  have later (n : Nat) : witness_run f (i+p*n) s = witness_run f i s := by
    induction n with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, add, ih, ← add, ← same]
  intro k
  cases h : live (witness_run f k s) with
  | true => rfl
  | false =>
    have stuck (j : Nat) : witness_run f j (witness_run f k s) = witness_run f k s := by
      induction j with
      | zero => rfl
      | succ j ih => rw [witness_run, terminal _ h, ih]
    have big : k ≤ i+p*k := by
      have := Nat.mul_le_mul_right k hp
      omega
    have eq := later k
    rw [← Nat.add_sub_of_le big, add, stuck] at eq
    rw [eq, active] at h
    contradiction
`

func (r leanModel) proveCycle(out *strings.Builder, t *target, claims []string) {
	length := t.flow.witness
	fmt.Fprintf(out, `  (%s) ∧
  ∀ k, witness_live (witness_run (witness_step%s) k (witness_start%s)) = true := by
  constructor
  · decide +kernel
  · refine witness_cycle _ _ _ ?_ %d %d ?_ ?_ ?_
    · intro s h
      cases s <;> first | rfl | contradiction
    all_goals decide +kernel
#print axioms witness
`, strings.Join(claims, " ∧\n   "), r.inputs, r.inputs, length.steps, length.period)
}
