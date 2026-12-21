import GoSource
import LeanGo

namespace GoBounds

def maxU64 : UInt64 := 18446744073709551615

-- Checked only against the temporary, faulty implementation.
theorem overflow_witness :
    implementation.source = source ∧
    implementation.eval maxU64 1 maxU64 = true ∧
    LeanGo.inBounds maxU64 1 maxU64 = false ∧
    maxU64.toNat + 1 > maxU64.toNat := by
  exact ⟨exact_source, by decide +kernel⟩

#print axioms overflow_witness
end GoBounds
