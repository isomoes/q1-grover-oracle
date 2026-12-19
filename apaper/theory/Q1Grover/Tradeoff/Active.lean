import Q1Grover.Tradeoff.Threshold
import Q1Grover.DirectSum.Pool
import Q1Grover.Minimum.Deadline

/-! A fixed point counts as workspace only when both its row and its
column are fixed. A step on the original register must still be a step
after these positions have been moved to the workspace. -/
namespace Q1Grover.Borrowed.Tradeoff
open Ambient DirectSum Combine Classical
noncomputable section
variable {n k g : Nat} {F : State (Fin n) → State (Fin n)}

theorem Step.focus_bound (h : Step F k g) :
    let t := Fintype.card (Still F)
    let m := Fintype.card (Active F)
    m + t = n ∧ k+t ≤ worst m ∧ m + overhead (k+t) ≤ 2*g := by
  intro t m
  have size := Fintype.card_congr (partition F)
  rw [Fintype.card_sum,Fintype.card_fin] at size
  obtain ⟨pos,_,c,no⟩ := h
  have lin := (Minimum.within_four.mpr c.four).linear.1
  let p : Active F ≃ Fin m := Fintype.equivFin _
  let G := fun s => focus F (s ∘ p) ∘ p.symm
  have iff (b) : FourCost F b g ↔ FourCost G (t+b) g := by
    rw [remove_identities lin]
    exact relabel_iff p fun s => funext fun i => by simp [G]
  have need (j) (sol : FourCost G j g) : k+t ≤ j :=
    Nat.le_of_not_gt fun lt => no ((iff (k-1)).mpr (sol.mono (by omega)))
  exact ⟨size,(((iff k).mp c).cap_lower (by omega) need).2⟩

/-- In particular no data position is available as an independent
identity near the first gate threshold. -/
theorem Step.core (h : Step F k g) (low : 2*g < n + 28) : Core F := by
  have bounds := h.focus_bound
  have pos := h.1
  intro i hi
  have nz : 0 < Fintype.card (Still F) :=
    Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  dsimp only at bounds
  unfold overhead at bounds
  split_ifs at bounds <;> omega

abbrev Extension (F : State (Fin n) → State (Fin n)) (b : Nat)
    (s : State (Fin n ⊕ Fin b)) := Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)

theorem data_active (h : Core F) {b : Nat} (w) (a : data w) :
    ¬Fixed (Extension F b) w := by
  obtain ⟨i,rfl⟩ := a
  exact h.not_fixed Sum.inl_injective (fun _ => rfl) i

theorem data_only (p : Four F 0) (b : Nat) : DataFour data (Extension F b) := by
  obtain ⟨L,U,V,R,act⟩ := p.mono (Nat.zero_le b)
  rw [← show run L U V R = Extension F b from funext act]
  by_contra bad
  exact (Nat.not_lt_of_ge (((contract act).2.2.2 0).mp p)) (kStar_pos bad)

end
end Q1Grover.Borrowed.Tradeoff
