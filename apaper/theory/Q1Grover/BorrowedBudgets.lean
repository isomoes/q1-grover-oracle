import Q1Grover.BorrowedGateBound
import Q1Grover.BorrowedSpectrum

/-! Joint gate/width budgets. Saturation holds for every gate cap.
At data width 3k, every target requiring k ≥ 3 borrowed wires needs
exactly 8k gates at deadline four, even if more wires are available. -/
namespace Q1Grover.Borrowed
open Ambient Combine

variable {n b k g : Nat} {F : State (Fin n) → State (Fin n)}

theorem Ambient.FourCost.weaken (h : FourCost F b g) {c : Nat} (le : g ≤ c) :
    FourCost F b c := by
  obtain ⟨L,U,V,R,act,w⟩ := h
  exact ⟨L,U,V,R,act,w.trans le⟩

theorem Ambient.Four.capacity (h : Four F b) : FourCost F b (2*(n+b)) := by
  classical
  obtain ⟨L,U,V,R,act⟩ := h
  have wires : borrowedCount (@data n b) = b := by
    let e : Fin b → Fin n ⊕ Fin b := Sum.inr
    have set : (Finset.univ.filter fun w => ¬data w) = Finset.univ.image e := by
      ext w; cases w <;> simp [e,data]
    have he : Function.Injective e := Sum.inr_injective
    rw [borrowedCount,set,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
  have le := usedBorrowed_le data L U V R
  rw [wires] at le
  have cap := GateBound.capacity data L U V R
  rw [count_data] at cap
  exact ⟨L,U,V,R,act,by omega⟩

theorem Ambient.FourCost.compress (h : FourCost F b g) :
    FourCost F (min (worst n) (g/8)) g := by
  obtain ⟨L,U,V,R,act,cost⟩ := h
  obtain ⟨rest,ind,eq,_⟩ := contract act
  obtain ⟨X,Y,Z,T,same,w,charge,c⟩ := four_gate_profile rest ind
  rw [count_data] at w
  exact pack_cost (D := data) Sum.inl_injective (fun _ => Iff.rfl)
    (same.symm ▸ rest) (by rw [same]; exact eq) (c.trans cost)
    (le_min (w.trans (min_le_left _ _)) (by omega))

theorem Ambient.FourCost.lower (h : FourCost F b g) (need : ∀ j, Four F j → k ≤ j) :
    8*k ≤ g := by
  have le := need _ h.compress.four
  omega

theorem universal_gate_budget (n k : Nat) :
    (∀ (F : State (Fin n) → State (Fin n)) (b g : Nat), FourCost F b g → FourCost F k g) ↔
      worst n ≤ k := by
  constructor
  · intro h
    apply (universal_budget n k).mp
    rintro F ⟨b,f⟩
    exact (h F b _ f.capacity).four
  exact fun bound _ _ _ h => h.compress.mono ((min_le_left _ _).trans bound)

/-- Equality holds for every action saturating the layer capacity.
The hypothesis already specifies feasibility at k. -/
theorem saturated_cost {F : State (Fin (3*k)) → State (Fin (3*k))}
    (tight : ∀ b, Four F b ↔ k ≤ b) (b g : Nat) :
    FourCost F b g ↔ k ≤ b ∧ 8*k ≤ g := by
  constructor
  · exact fun h => ⟨(tight _).mp h.four,h.lower fun j => (tight j).mp⟩
  rintro ⟨le,c⟩
  exact (((tight k).mpr le_rfl).capacity.mono le).weaken (by omega)

theorem saturated_family (k : Nat) (hk : 3 ≤ k) :
    ∃ F : State (Fin (3*k)) → State (Fin (3*k)), ∀ b g,
      FourCost F b g ↔ k ≤ b ∧ 8*k ≤ g := by
  have cap : k ≤ worst (3*k) := by unfold worst; split <;> omega
  obtain ⟨F,tight⟩ := (threshold_iff _ _).mpr cap
  exact ⟨F,saturated_cost tight⟩

end Q1Grover.Borrowed
