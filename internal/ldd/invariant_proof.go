package ldd

import (
	"fmt"
	"strings"
)

// Arithmetic identities used when composing prefix sums. The exported
// file proves each identity it needs with the same Lean toolchain.
func (r leanModel) lemmas(out *strings.Builder, t *target) {
	emit := func(proof string) { out.WriteString(strings.ReplaceAll(proof, "gpiINDEX", r.prefix)) }
	if r.uses(t, "sumSquares") {
		emit(squaresProof)
	}
	if r.uses(t, "sumCubes") {
		emit(cubesProof)
	}
	if containsOp(t.impl, "%") {
		emit(oddStep)
	}
	clip := r.uses(t, "min")
	if clip {
		emit(clipStep)
	}
	if !r.uses(t, "triangle") {
		return
	}
	emit(triangleStep + trianglePrev)
	if clip {
		emit(cappedSumStep)
	}
	if containsOp(t.spec, "*") {
		emit(squareSum + scaledMod)
		if containsOp(t.spec, "triangle") {
			emit(gridSum)
		}
	}
}

// Reduce a product of prefix sums to additions that omega can check.
// Moduli on counters are removed only when Lean proves they are redundant.
func (r leanModel) normalizeProducts(out *strings.Builder, f *expr) {
	out.WriteString("      all_goals try omega\n")
	if width := f.args[0].bits; f.depth() == 0 && width > 0 {
		fmt.Fprintf(out, "      all_goals try rw [Nat.mod_eq_of_lt (show k < 2 ^ %d by omega)]\n", width)
		fmt.Fprintf(out, "      all_goals try rw [Nat.mod_eq_of_lt (show k + 1 < 2 ^ %d by omega)]\n", width)
	}
	fmt.Fprintf(out, `      all_goals try simp only
      all_goals try simp only [Nat.add_assoc]
      all_goals try rw [%s_scaled]
      all_goals try rw [Nat.add_sub_cancel]
      all_goals try rw [_next]
      all_goals try rw [_prior]
      all_goals try simp only [Nat.mod_add_mod]
      all_goals try simp only [Nat.mul_add]
      all_goals try simp only [Nat.add_mul]
      all_goals try simp only [Nat.one_mul]
      all_goals try simp only [Nat.mul_one]
      all_goals try simp only [Prod.mk.injEq]
`, r.prefix)
}

const clipStep = `
theorem gpiINDEX_clip (k c w : Nat) :
    min (k + 1) c * w = min k c * w + (if k < c then w else 0) := by
  split
  · rw [Nat.min_eq_left (show k + 1 ≤ c by omega),
        Nat.min_eq_left (show k ≤ c by omega), Nat.add_mul, Nat.one_mul]
  · rw [Nat.min_eq_right (show c ≤ k + 1 by omega),
        Nat.min_eq_right (show c ≤ k by omega), Nat.add_zero]

`

const trianglePrev = `
theorem gpiINDEX_prev (k : Nat) :
    k * (k + 1) / 2 = (k - 1) * (k - 1 + 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ j => exact gpiINDEX_step j

`

const squareSum = `
theorem gpiINDEX_square (k : Nat) :
    k * k = k + 2 * ((k - 1) * (k - 1 + 1) / 2) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [Nat.succ_mul, Nat.mul_succ, Nat.add_sub_cancel]
    have := gpiINDEX_prev j
    omega

`

const cappedSumStep = `
theorem gpiINDEX_cap (k c : Nat) :
    (min (k+1) c - 1) * (min (k+1) c - 1 + 1) / 2 + (k+1-c)*c =
    (min k c - 1) * (min k c - 1 + 1) / 2 + (k-c)*c + min c k := by
  by_cases h : k < c
  · rw [Nat.min_eq_left (show k + 1 ≤ c by omega), Nat.min_eq_left (show k ≤ c by omega),
        Nat.min_eq_right (show k ≤ c by omega), Nat.sub_eq_zero_of_le (show k+1 ≤ c by omega),
        Nat.sub_eq_zero_of_le (show k ≤ c by omega), Nat.zero_mul, Nat.add_sub_cancel]
    have := gpiINDEX_prev k
    omega
  · have hc : c ≤ k := by omega
    rw [Nat.min_eq_right (show c ≤ k + 1 by omega), Nat.min_eq_right hc,
        Nat.min_eq_left hc, Nat.succ_sub hc, Nat.succ_mul, Nat.add_assoc]

`

const gridSum = `
theorem gpiINDEX_add (a b : Nat) :
    (a+b) * (a+b+1) / 2 = a * (a+1) / 2 + b * (b+1) / 2 + b*a := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, gpiINDEX_step, ih, gpiINDEX_step, Nat.succ_mul]
    omega

theorem gpiINDEX_grid (n m : Nat) :
   (n*m) * (n*m+1) / 2 = m * (m * ((n-1) * (n-1+1) / 2)) + n * ((m-1) * (m-1+1) / 2) + n * m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, gpiINDEX_add, ih, Nat.add_sub_cancel, gpiINDEX_prev k, gpiINDEX_prev m]
    grind

`

const scaledMod = `
theorem gpiINDEX_scaled (x y z w p : Nat) :
    (x + (y * (z % p) + w)) % p = (x + (y * z + w)) % p := by
  rw [Nat.add_mod, Nat.add_mod (y * (z % p)), Nat.mul_mod_mod,
      ← Nat.add_mod (y*z) w, ← Nat.add_mod]

`

// The definitions of sumSquares and sumCubes are closed forms. Establish
// their finite differences independently of the Go loop.
const squaresProof = `
theorem gpiINDEX_squaresStep (k : Nat) :
    (k+1) * (k+1+1) * (2*(k+1)+1) / 6 = k * (k+1) * (2*k+1) / 6 + (k+1)*(k+1) := by
  have h : (k+1) * (k+1+1) * (2*(k+1)+1) =
           k * (k+1) * (2*k+1) + (k+1)*(k+1)*6 := by grind
  rw [h, Nat.add_mul_div_right _ _ (by decide : 0 < 6)]

theorem gpiINDEX_squaresPrev (k : Nat) :
    k * (k+1) * (2*k+1) / 6 =
    (k-1) * (k-1+1) * (2*(k-1)+1) / 6 + k*k := by
  cases k with
  | zero => rfl
  | succ j => exact gpiINDEX_squaresStep j

`

const cubesProof = `
theorem gpiINDEX_cubeStep (k : Nat) :
    (k+1) * (k+1+1) / 2 * ((k+1) * (k+1+1) / 2) =
    k * (k+1) / 2 * (k * (k+1) / 2) + (k+1)*(k+1)*(k+1) := by
  have h : (k+1)*(k+1+1)/2 = k*(k+1)/2 + (k+1) := by
    rw [Nat.mul_succ (k+1), Nat.succ_mul k (k+1), Nat.add_assoc, ← Nat.mul_two,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  have he : k*(k+1) = 2 * (k*(k+1)/2) := by
    clear h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ (k+1), Nat.succ_mul k (k+1), Nat.add_assoc, ← Nat.mul_two,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      omega
  rw [h]
  grind

theorem gpiINDEX_cubePrev (k : Nat) :
    k * (k+1) / 2 * (k * (k+1) / 2) =
    (k-1) * (k-1+1) / 2 * ((k-1) * (k-1+1) / 2) + k*k*k := by
  cases k with
  | zero => rfl
  | succ j => exact gpiINDEX_cubeStep j

`

const oddStep = `
theorem gpiINDEX_oddStep (k : Nat) :
    ((k+1)/2) * ((k+1)/2) = k/2 * (k/2) + (if k%2 = 0 then 0 else k) := by
  split
  · rw [show (k+1)/2 = k/2 by omega, Nat.add_zero]
  · have h : k = 2 * (k/2) + 1 := by omega
    rw [show (k+1)/2 = k/2 + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

`

// The final contract can drop a modulus only if its value fits. Derive
// the bound for a triangular number or a sum of squares in Lean.
func (r leanModel) sumBounds(out *strings.Builder, t *target) {
	next := 0
	var visit func(*expr)
	visit = func(e *expr) {
		if e.op == "triangle" || e.op == "sumSquares" {
			arg := e.args[0]
			for arg.op == "-" {
				arg = arg.args[0]
			}
			if arg.op == "min" {
				if arg.args[1].op == "lit" {
					arg = arg.args[1]
				} else {
					arg = arg.args[0]
				}
			}
			if arg.op == "var" || arg.op == "lit" {
				x, m := r.term(e.args[0]), t.upper(arg)
				if e.op == "sumSquares" {
					fmt.Fprintf(out, "  have _sumBound%d : %s * (%s + 1) * (2 * %s + 1) ≤ %s * (%s + 1) * (2 * %s + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)\n", next, x, x, x, m, m, m)
				} else if e.args[0].op != "var" {
					fmt.Fprintf(out, "  have _sumBound%d : %s * (%s + 1) ≤ %s * (%s + 1) := Nat.mul_le_mul (by omega) (by omega)\n", next, x, x, m, m)
				}
				next++
			}
		}
		for _, x := range e.args {
			visit(x)
		}
	}
	visit(t.spec)
}
