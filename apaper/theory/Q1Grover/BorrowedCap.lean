import Q1Grover.BorrowedSecondStep

/-! The full budget curve for the four-layer class. A threshold at zero
wires has no gate requirement; the positive thresholds use `overhead`. -/
namespace Q1Grover.Borrowed
open Ambient Combine

variable {n g k b : Nat} {F : State (Fin n) → State (Fin n)}

def overhead (k : Nat) := if k = 1 then 18 else if k = 2 then 29 else 13*k

def capWidth (n g : Nat) :=
  if 2*g < n + 18 then 0
  else if 2*g < n + 29 then min (worst n) 1
  else jointBound n g

theorem le_capWidth (pos : 0 < k) :
    k ≤ capWidth n g ↔ k ≤ worst n ∧ n + overhead k ≤ 2*g := by
  unfold capWidth jointBound overhead
  split_ifs <;> omega

theorem capWidth_le (n g : Nat) : capWidth n g ≤ jointBound n g := by
  unfold capWidth jointBound
  split_ifs <;> omega

theorem Ambient.FourCost.cap_minimum (h : FourCost F b g) :
    ∃ k, FourCost F k g ∧ (∀ j, FourCost F j g → k ≤ j) ∧
      k ≤ min b (capWidth n g) := by
  obtain ⟨k,t,m,le⟩ := h.minimum
  refine ⟨k,t,m,le_min (m _ h) ?_⟩
  by_cases pos : 0 < k
  · have a := (le_jointBound pos).mp (le.trans (min_le_right _ _))
    apply (le_capWidth pos).mpr
    refine ⟨a.1,?_⟩
    unfold overhead
    split
    · exact (h.first_lower (fun small => by have := m _ small; omega)).2
    split
    · exact (h.second_lower (fun small => by have := m _ small; omega)).2
    exact a.2
  omega

theorem Ambient.FourCost.at_cap (h : FourCost F b g) :
    FourCost F (min b (capWidth n g)) g := by
  obtain ⟨_,t,_,le⟩ := h.cap_minimum
  exact t.mono le

theorem Ambient.FourCost.cap_lower (h : FourCost F b g) (pos : 0 < k)
    (need : ∀ j, FourCost F j g → k ≤ j) :
    k ≤ b ∧ k ≤ worst n ∧ n + overhead k ≤ 2*g :=
  ⟨need _ h,(le_capWidth pos).mp ((need _ h.at_cap).trans (min_le_right _ _))⟩

/-- The same target realizes the width threshold even without a gate cap.
For every width the exact four-layer cost is fixed by one inequality. -/
theorem cap_family (pos : 0 < k) (le : k ≤ worst n) :
    ∃ F : State (Fin n) → State (Fin n), (∀ b, Four F b ↔ k ≤ b) ∧
      ∀ b g, FourCost F b g ↔ k ≤ b ∧ n + overhead k ≤ 2*g := by
  by_cases one : k = 1
  · subst k
    exact first_family (one_le_worst.mp le)
  by_cases two : k = 2
  · subst k
    exact second_family (two_le_worst.mp le)
  rw [show overhead k = 13*k by simp [overhead,one,two]]
  exact joint_family (by omega) le

/-- All thresholds up to the cap are attained. The case of zero gates
and the empty data register are included. -/
theorem cap_threshold (n g k : Nat) :
    (∃ F : State (Fin n) → State (Fin n), ∀ b, FourCost F b g ↔ k ≤ b) ↔
      k ≤ capWidth n g := by
  constructor
  · rintro ⟨F,t⟩
    have h := (t k).mpr le_rfl
    exact ((t _).mp h.at_cap).trans (min_le_right _ _)
  intro h
  by_cases pos : 0 < k
  · obtain ⟨le,c⟩ := (le_capWidth pos).mp h
    obtain ⟨F,_,t⟩ := cap_family pos le
    exact ⟨F,fun b => by rw [t,and_iff_left c]⟩
  rw [show k = 0 by omega]
  refine ⟨id,fun b => iff_of_true ?_ (Nat.zero_le b)⟩
  refine ⟨.empty,.empty,.empty,.empty,fun s => ?_,?_⟩
  · simp only [run,Layer.empty_act]
    funext w; cases w <;> rfl
  simp [Layer.cost,Layer.edges,Layer.empty]

theorem cap_step (n b g : Nat) :
    (∃ F : State (Fin n) → State (Fin n), FourCost F (b+1) g ∧ ¬FourCost F b g) ↔
      b < capWidth n g := by
  constructor
  · rintro ⟨_,h,no⟩
    exact Nat.lt_of_not_ge fun le => no (h.at_cap.mono ((min_le_right _ _).trans le))
  intro lt
  obtain ⟨F,t⟩ := (cap_threshold n g (b+1)).mpr lt
  exact ⟨F,(t _).mpr le_rfl,fun small => Nat.not_succ_le_self b ((t b).mp small)⟩

/-- At fixed gate budget, the exact common width for the whole class. -/
theorem cap_universal (n g k : Nat) :
    (∀ (F : State (Fin n) → State (Fin n)) (b : Nat), FourCost F b g → FourCost F k g) ↔
      capWidth n g ≤ k := by
  constructor
  · intro h
    obtain ⟨F,t⟩ := (cap_threshold n g (capWidth n g)).mpr le_rfl
    exact (t k).mp (h F _ ((t _).mpr le_rfl))
  exact fun le _ _ h => h.at_cap.mono ((min_le_right _ _).trans le)

/-- Every positive step can be witnessed by an actual depth separation,
even allowing a larger gate budget on the narrow side. The same action
is realizable at depth five on data alone within the original cap. -/
theorem cap_jump (n g k : Nat) (pos : 0 < k) :
    (∃ F : State (Fin n) → State (Fin n),
      (∃ c, DataFiveCost F c ∧ c + 3*k ≤ g) ∧
      ∀ b, Five F b ∧ ¬Three F b ∧ (Four F b ↔ k ≤ b) ∧
        (FourCost F b g ↔ k ≤ b)) ↔ k ≤ capWidth n g := by
  constructor
  · rintro ⟨F,_,t⟩
    exact (cap_threshold n g k).mp ⟨F,fun b => (t b).2.2.2⟩
  intro h
  obtain ⟨le,c⟩ := (le_capWidth pos).mp h
  obtain ⟨F,w,f⟩ := cap_family pos le
  have atK := (f k g).mpr ⟨le_rfl,c⟩
  refine ⟨F,atK.eliminate (fun b => (w b).mp),fun b => ⟨atK.four.five b,?_,w b,?_⟩⟩
  · exact fun t => Nat.not_le_of_lt pos ((w 0).mp t.four_zero)
  rw [f,and_iff_left c]

end Q1Grover.Borrowed
