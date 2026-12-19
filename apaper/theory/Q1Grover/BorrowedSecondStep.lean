import Q1Grover.BorrowedTwo
import Q1Grover.BorrowedPair8
import Q1Grover.BorrowedPair9
import Q1Grover.BorrowedFirstStep

/-! The cost threshold for two indispensable borrowed wires. -/
namespace Q1Grover.Borrowed
open Ambient Combine

variable {n b g : Nat} {F : State (Fin n) → State (Fin n)}

theorem two_le_worst : 2 ≤ worst n ↔ 8 ≤ n := by
  unfold worst
  split <;> omega

theorem Ambient.FourCost.second_lower (h : FourCost F b g) (no : ¬FourCost F 1 g) :
    8 ≤ n ∧ n + 29 ≤ 2*g := by
  obtain ⟨k,t,m,le⟩ := h.minimum
  have big : 2 ≤ k := Nat.lt_of_not_ge fun a => no (t.mono a)
  have c := (le_jointBound (show 0 < k by omega)).mp (le.trans (min_le_right _ _))
  refine ⟨two_le_worst.mp (big.trans c.1),?_⟩
  by_cases two : k = 2
  · subst k
    exact t.two_lower no
  omega

/-- Separate bases at 8 and 9 data wires avoid padding with an identity
wire. The cost is exactly the ceiling of `(n+29)/2`. -/
theorem second_upper (hn : 8 ≤ n) : CostBlock n 2 ((n+30)/2) := by
  rcases (show n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with rfl|rfl|rfl|gap
  · exact Pair8.block
  · exact Pair9.block
  · exact Pair8.block.pad_two
  have h := Pair9.block.pad gap
  rwa [show 19 + (n-9+1)/2 = (n+30)/2 by omega] at h

theorem second_family (hn : 8 ≤ n) :
    ∃ F : State (Fin n) → State (Fin n), (∀ b, Four F b ↔ 2 ≤ b) ∧
      ∀ b g, FourCost F b g ↔ 2 ≤ b ∧ n + 29 ≤ 2*g := by
  obtain ⟨F,w,c⟩ := (second_upper hn).family
  refine ⟨F,w,fun b g => ⟨fun h => ⟨(w b).mp h.four,
    (h.second_lower fun a => Nat.not_succ_le_self 1 ((w 1).mp a.four)).2⟩,?_⟩⟩
  rintro ⟨le,t⟩
  exact (c.mono le).weaken (by omega)

theorem second_step_sufficient (n g : Nat) (le : 8 ≤ n) (cost : n + 29 ≤ 2*g) :
    ∃ F : State (Fin n) → State (Fin n), FourCost F 2 g ∧ ¬Four F 1 := by
  obtain ⟨F,w,c⟩ := second_family le
  exact ⟨F,(c _ _).mpr ⟨le_rfl,cost⟩,fun h => Nat.not_succ_le_self 1 ((w 1).mp h)⟩

theorem second_step (n g : Nat) :
    (∃ F : State (Fin n) → State (Fin n), FourCost F 2 g ∧ ¬FourCost F 1 g) ↔
      8 ≤ n ∧ n + 29 ≤ 2*g := by
  constructor
  · rintro ⟨_,h,no⟩
    exact h.second_lower no
  rintro ⟨hn,c⟩
  obtain ⟨F,h,no⟩ := second_step_sufficient n g hn c
  exact ⟨F,h,fun t => no t.four⟩

theorem one_sufficient (n g : Nat) :
    (∀ (F : State (Fin n) → State (Fin n)) (b : Nat), FourCost F b g → FourCost F 1 g) ↔
      n < 8 ∨ 2*g < n + 29 := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨F,f,no⟩ := (second_step n g).mpr (by omega)
    exact no (h F 2 f)
  intro c F b h
  by_contra no
  have := h.second_lower no
  omega

end Q1Grover.Borrowed
