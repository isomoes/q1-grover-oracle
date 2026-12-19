import Q1Grover.BorrowedCoverage
import Q1Grover.BorrowedPadding

/-! A gate cap is fixed before minimizing the width. This distinction
matters for the upper bound on the whole feasible class. For k ≥ 3
the same example witnesses the depth jump even without a gate cap. -/
namespace Q1Grover.Borrowed
open Ambient Combine

variable {n b g k : Nat} {F : State (Fin n) → State (Fin n)}

/-- Both subtractions and division are on natural numbers. -/
def jointBound (n g : Nat) : Nat := min (worst n) ((2*g-n)/13)

theorem le_jointBound (pos : 0 < k) :
    k ≤ jointBound n g ↔ k ≤ worst n ∧ n + 13*k ≤ 2*g := by
  unfold jointBound
  omega

/-- This minimum concerns a single action, and the original cap is retained. -/
theorem Ambient.FourCost.minimum (h : FourCost F b g) :
    ∃ k, FourCost F k g ∧ (∀ j, FourCost F j g → k ≤ j) ∧
      k ≤ min b (jointBound n g) := by
  classical
  have ex : ∃ j, FourCost F j g := ⟨b,h⟩
  let k := Nat.find ex
  have a : FourCost F k g := Nat.find_spec ex
  have low : ∀ j, FourCost F j g → k ≤ j := fun _ t => Nat.find_min' ex t
  refine ⟨k,a,low,le_min (low b h) ?_⟩
  by_cases pos : 0 < k
  · exact (le_jointBound pos).mpr
      ⟨(low _ h.compress).trans (min_le_left _ _),a.coverage low pos⟩
  omega

theorem Ambient.FourCost.joint (h : FourCost F b g) :
    FourCost F (min b (jointBound n g)) g := by
  obtain ⟨_,t,_,le⟩ := h.minimum
  exact t.mono le

theorem Ambient.FourCost.necessary (h : FourCost F b g) (pos : 0 < k)
    (need : ∀ j, FourCost F j g → k ≤ j) :
    k ≤ b ∧ k ≤ worst n ∧ n + 13*k ≤ 2*g :=
  ⟨need _ h,(le_jointBound pos).mp ((need _ h.joint).trans (min_le_right _ _))⟩

/-- A single action simultaneously attains the least width and gate count.
The first conjunct quantifies over unrestricted gate counts. -/
theorem joint_family (big : 3 ≤ k) (le : k ≤ worst n) :
    ∃ F : State (Fin n) → State (Fin n), (∀ b, Four F b ↔ k ≤ b) ∧
      ∀ b g, FourCost F b g ↔ k ≤ b ∧ n + 13*k ≤ 2*g := by
  obtain ⟨F,t,c⟩ := padded_family big le
  refine ⟨F,t,fun b g => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨w,_,a⟩ := h.necessary (k := k) (by omega) (fun j f => (t j).mp f.four)
    exact ⟨w,a⟩
  rintro ⟨w,a⟩
  exact (c.mono w).weaken (by omega)

/-- At fixed cap g, the (b+1)-st wire enlarges the feasible class exactly
under these two numerical conditions, for b ≥ 2. -/
theorem joint_step (n b g : Nat) (base : 2 ≤ b) :
    (∃ F : State (Fin n) → State (Fin n), FourCost F (b+1) g ∧ ¬FourCost F b g) ↔
      b < worst n ∧ n + 13*(b+1) ≤ 2*g := by
  constructor
  · rintro ⟨F,h,no⟩
    have need (j) (a : FourCost F j g) : b+1 ≤ j :=
      Nat.lt_of_not_ge (fun w => no (a.mono w))
    exact (h.necessary (by omega) need).2
  rintro ⟨lt,c⟩
  obtain ⟨F,_,eq⟩ := joint_family (k := b+1) (by omega) lt
  exact ⟨F,(eq _ _).mpr ⟨le_rfl,c⟩,fun t => Nat.not_succ_le_self b ((eq _ _).mp t).1⟩

/-- The smallest common budget for all actions under one gate cap. -/
theorem joint_universal (n g k : Nat) (big : 3 ≤ jointBound n g) :
    (∀ (F : State (Fin n) → State (Fin n)) (b : Nat), FourCost F b g → FourCost F k g) ↔
      jointBound n g ≤ k := by
  constructor
  · intro h
    obtain ⟨w,c⟩ := (le_jointBound (n := n) (g := g) (k := jointBound n g)
      (by omega)).mp le_rfl
    obtain ⟨F,_,eq⟩ := joint_family big w
    exact ((eq k g).mp (h F _ ((eq _ _).mpr ⟨le_rfl,c⟩))).1
  exact fun le _ _ h => h.joint.mono ((min_le_right _ _).trans le)

end Q1Grover.Borrowed
