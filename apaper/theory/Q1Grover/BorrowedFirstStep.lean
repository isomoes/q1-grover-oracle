import Q1Grover.BorrowedJoint
import Q1Grover.BorrowedShortPadding
import Q1Grover.BorrowedOne

/-! The exact gate cap at which one borrowed wire first helps.
This statement includes all n, even when two or more wires could be useful. -/
namespace Q1Grover.Borrowed
open Ambient Combine

variable {n b g : Nat} {F : State (Fin n) → State (Fin n)}

theorem one_le_worst : 1 ≤ worst n ↔ 5 ≤ n := by
  unfold worst
  split <;> omega

/-- No budget, even an unlimited supply of wires, can circumvent
the cost of the first step. -/
theorem Ambient.FourCost.first_lower (h : FourCost F b g) (no : ¬FourCost F 0 g) :
    5 ≤ n ∧ n + 18 ≤ 2*g := by
  obtain ⟨k,t,m,le⟩ := h.minimum
  have pos : 0 < k := Nat.pos_of_ne_zero fun z => no (z ▸ t)
  have c := (le_jointBound pos).mp (le.trans (min_le_right _ _))
  refine ⟨one_le_worst.mp (pos.trans_le c.1),?_⟩
  by_cases one : k = 1
  · subst k
    exact t.one_lower no
  omega

theorem first_family (hn : 5 ≤ n) :
    ∃ F : State (Fin n) → State (Fin n), (∀ b, Four F b ↔ 1 ≤ b) ∧
      ∀ b g, FourCost F b g ↔ 1 ≤ b ∧ n + 18 ≤ 2*g := by
  obtain ⟨F,w,c⟩ := (one_family_upper (one_le_worst.mpr hn)).family
  refine ⟨F,w,fun b g => ⟨fun h => ⟨(w b).mp h.four,
    (h.first_lower fun a => Nat.not_succ_le_self 0 ((w 0).mp a.four)).2⟩,?_⟩⟩
  rintro ⟨le,t⟩
  exact (c.mono le).weaken (by omega)

theorem first_step (n g : Nat) :
    (∃ F : State (Fin n) → State (Fin n), FourCost F 1 g ∧ ¬FourCost F 0 g) ↔
      5 ≤ n ∧ n + 18 ≤ 2*g := by
  constructor
  · rintro ⟨_,h,no⟩
    exact h.first_lower no
  rintro ⟨hn,t⟩
  obtain ⟨F,_,w⟩ := first_family hn
  exact ⟨F,(w _ _).mpr ⟨le_rfl,t⟩,fun h => Nat.not_succ_le_self 0 ((w _ _).mp h).1⟩

theorem zero_sufficient (n g : Nat) :
    (∀ (F : State (Fin n) → State (Fin n)) (b : Nat), FourCost F b g → FourCost F 0 g) ↔
      n < 5 ∨ 2*g < n + 18 := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨F,f,no⟩ := (first_step n g).mpr (by omega)
    exact no (h F 1 f)
  intro c F b h
  by_contra no
  have := h.first_lower no
  omega

end Q1Grover.Borrowed
