import Q1Grover.BorrowedSpectrumBase
import Q1Grover.BorrowedProfile9Two
import Q1Grover.BorrowedDeadline

/-! At fixed data width the attainable minimum borrowed widths form
an interval. Every positive threshold is an exact five-to-four depth jump. -/
namespace Q1Grover.Borrowed
open Ambient Combine

theorem threshold_iff (n k : Nat) : Threshold n k ↔ k ≤ worst n := by
  constructor
  · rintro ⟨F,h⟩
    exact (h _).mp ((h k).mpr le_rfl).upper
  intro le
  by_cases pos : 0 < k
  · exact (block_of_budget Profile9Two.block pos le).threshold
  rw [show k = 0 by omega]
  exact threshold_zero n

theorem depth_jump {n k : Nat} (pos : 0 < k) (le : k ≤ worst n) :
    ∃ F : State (Fin n) → State (Fin n), ∀ b,
      Five F b ∧ ¬Three F b ∧ (Four F b ↔ k ≤ b) := by
  obtain ⟨F,h⟩ := (threshold_iff n k).mpr le
  refine ⟨F,fun b => ⟨((h k).mpr le_rfl).five b,?_,h b⟩⟩
  intro short
  exact (Nat.not_le_of_lt pos) ((h 0).mp short.four_zero)

/-- Strict inclusion is necessary and sufficient below saturation. -/
theorem strict_step (n b : Nat) :
    (∃ F : State (Fin n) → State (Fin n), Four F (b+1) ∧ ¬Four F b) ↔ b < worst n := by
  constructor
  · rintro ⟨F,h,no⟩
    exact Nat.lt_of_not_ge fun le => no (h.upper.mono le)
  intro lt
  obtain ⟨F,h⟩ := (threshold_iff n (b+1)).mpr lt
  exact ⟨F,(h _).mpr le_rfl,fun small => Nat.not_succ_le_self b ((h b).mp small)⟩

end Q1Grover.Borrowed
