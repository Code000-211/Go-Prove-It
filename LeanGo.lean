namespace LeanGo

/-- Remaining returns the unused capacity, or zero if used exceeds size. -/
@[export lg_Remaining]
def remaining (size used : UInt64) : UInt64 :=
  if used ≤ size then size - used else 0

theorem remaining_toNat (size used : UInt64) :
    (remaining size used).toNat = size.toNat - used.toNat := by
  unfold remaining
  split
  · exact UInt64.toNat_sub_of_le _ _ ‹_›
  · rename_i h
    rw [UInt64.le_iff_toNat_le] at h
    rw [UInt64.toNat_zero, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]

/-- InBounds reports whether count bytes starting at offset fit in size bytes. -/
@[export lg_InBounds]
def inBounds (offset count size : UInt64) : Bool :=
  decide (offset ≤ size ∧ count ≤ remaining size offset)

-- Addition in Nat specifies the mathematical sum, even above UInt64.max.
theorem inBounds_iff (offset count size : UInt64) :
    inBounds offset count size = true ↔ offset.toNat + count.toNat ≤ size.toNat := by
  simp only [inBounds, decide_eq_true_eq, UInt64.le_iff_toNat_le, remaining_toNat]
  omega

/-- Take returns up to limit Unicode code points from the start of text. -/
@[export lg_Take]
def take (text : String) (limit : UInt64) : String :=
  (text.take limit.toNat).copy

theorem take_length (text : String) (limit : UInt64) :
    (take text limit).length = min limit.toNat text.length := by
  rw [take, ← String.length_toList, String.toList_copy_take, List.length_take,
    String.length_toList]

end LeanGo
