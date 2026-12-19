import Q1Grover.BorrowedExactBase
import Q1Grover.BorrowedProfile5
import Q1Grover.BorrowedProfile6
import Q1Grover.BorrowedProfile8
import Q1Grover.BorrowedProfile9
import Q1Grover.BorrowedProfile12
import Q1Grover.BorrowedProfile15

/-! The exact worst-case borrowed width for four CNOT matching layers,
for every data width. No search or certificate premise remains. -/
namespace Q1Grover.Borrowed
open Ambient Combine

theorem worst_attained (n : Nat) : Attains n (worst n) :=
  lower_all Profile5.block Profile6.block.attains Profile8.block.attains
    Profile9.block Profile12.block Profile15.block n

/-- Every four-layer action fits the bound, and one action requires
the entire bound even when given arbitrarily many other idle wires. -/
theorem exact_width (n : Nat) :
    (∀ (F : State (Fin n) → State (Fin n)) (b : Nat), Four F b → Four F (worst n)) ∧
    ∃ F : State (Fin n) → State (Fin n), ∀ b, Four F b ↔ worst n ≤ b :=
  ⟨fun _ _ => Four.upper,(worst_attained n).threshold⟩

/-- Exactly which budgets attain the unrestricted four-layer class? -/
theorem universal_budget (n k : Nat) :
    (∀ F : State (Fin n) → State (Fin n), (∃ b, Four F b) → Four F k) ↔
    worst n ≤ k := by
  obtain ⟨upper,F,tight⟩ := exact_width n
  constructor
  · intro all
    exact (tight k).mp (all F ⟨_,(tight _).mpr le_rfl⟩)
  rintro le G ⟨b,h⟩
  exact (upper G b h).mono le

end Q1Grover.Borrowed
