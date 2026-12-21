import GoSource
import LeanGo

namespace GoBounds

-- Different implementations use different subsets of these operators.
attribute [local simp] UInt64.le_iff_toNat_le UInt64.lt_iff_toNat_lt
  UInt64.toNat_add UInt64.toNat_sub

theorem correct (offset count size : UInt64) :
    implementation.eval offset count size = true ↔
      offset.toNat + count.toNat ≤ size.toNat := by
  simp [implementation, Test.eval, Word.eval, Arg.eval]
  have ho := offset.toNat_lt
  have hc := count.toNat_lt
  have hs := size.toNat_lt
  omega

-- The same term must reconstruct the actual source AND agree with the
-- executable Lean function for all inputs.
theorem verified :
    implementation.source = source ∧
    ∀ o c s : UInt64, implementation.eval o c s = LeanGo.inBounds o c s := by
  refine ⟨exact_source, ?_⟩
  intro o c s
  exact Bool.eq_iff_iff.mpr ((correct o c s).trans (LeanGo.inBounds_iff o c s).symm)

#print axioms verified
end GoBounds
