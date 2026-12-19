import Q1Grover.BorrowedSharp
import Q1Grover.BorrowedBudgets

/-! The fifth layer can save exactly three gates per necessary borrowed
wire. The witness is the representative of orbit seven in the census. -/
namespace Q1Grover.Borrowed.Sharp
open Ambient

theorem width (b : Nat) : Four target b ↔ 1 ≤ b := by
  constructor
  · intro h
    by_contra bad
    rw [show b = 0 by omega] at h
    obtain ⟨L,U,V,R,eq⟩ := h.data_of_zero
    exact no_four L U V R eq
  intro le
  exact (show FourCost target 1 12 from borrowed_upper).four.mono le

theorem data_cost (g : Nat) : DataFiveCost target g ↔ 9 ≤ g := by
  constructor
  · rintro ⟨L,U,E,V,R,eq,c⟩
    exact (data_lower L U E V R eq).trans c
  intro le
  obtain ⟨_,⟨L,U,E,V,R,eq,c⟩,bound⟩ :=
    (show FourCost target 1 12 from borrowed_upper).eliminate (fun j => (width j).mp)
  exact ⟨L,U,E,V,R,eq,by omega⟩

theorem borrowed_cost (b g : Nat) : FourCost target b g ↔ 1 ≤ b ∧ 12 ≤ g := by
  constructor
  · intro h
    obtain ⟨c,d,le⟩ := h.eliminate (fun j => (width j).mp)
    have := (data_cost c).mp d
    exact ⟨(width b).mp h.four,by omega⟩
  rintro ⟨le,c⟩
  exact ((show FourCost target 1 12 from borrowed_upper).mono le).weaken c

theorem penalty :
    (∀ b, Five target b ∧ ¬Three target b ∧ (Four target b ↔ 1 ≤ b)) ∧
    (∀ g, DataFiveCost target g ↔ 9 ≤ g) ∧
    (∀ b g, FourCost target b g ↔ 1 ≤ b ∧ 12 ≤ g) :=
  ⟨fun b => ⟨((data_cost 9).mpr le_rfl).five b,
    fun h => Nat.not_succ_le_self 0 ((width 0).mp h.four_zero),width b⟩,
    data_cost,borrowed_cost⟩

end Q1Grover.Borrowed.Sharp
