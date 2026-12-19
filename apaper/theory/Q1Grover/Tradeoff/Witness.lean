import Q1Grover.Tradeoff.Register8
import Q1Grover.Tradeoff.Register9
import Q1Grover.Tradeoff.Threshold
import Q1Grover.DirectSum.Batch
import Q1Grover.Minimum.Deadline

/-! One matrix, one deadline, a strict width versus gate tradeoff. -/
namespace Q1Grover.Borrowed.Tradeoff
open Ambient DirectSum

abbrev Witness (F : State (Fin 8) → State (Fin 8)) :=
  Table.Model F Register8.matrix Register8.dual ∧ FourCost F 0 16 ∧ FourCost F 1 15

theorem witness : ∃ F, Witness F := by
  obtain ⟨F,m,x⟩ := Register8.upper
  obtain ⟨G,d,y⟩ := Register9.upper
  have eq := same_matrix m d x.four y.four
  exact ⟨F,m,x,eq.symm ▸ y⟩

variable {F : State (Fin 8) → State (Fin 8)}

theorem Witness.core (w : Witness F) : Core F :=
  fun i fixed => w.1.nontrivial i fixed.1 fixed.2

/-- Extra wires beyond the ninth cannot reduce the gate budget further.
Below sixteen gates the general compression bound leaves at most one. -/
theorem Witness.curve (w : Witness F) (b g : Nat) :
    FourCost F b g ↔ 15 ≤ g ∧ (b = 0 → 16 ≤ g) := by
  constructor
  · intro h
    have low : 15 ≤ g := by
      by_contra bad
      have v : FourCost F 1 g := h.compress.mono ((min_le_right _ _).trans (by omega))
      exact bad (Register9.optimal w.1 v)
    exact ⟨low,fun zero => Register8.optimal w.1 (zero ▸ h)⟩
  rintro ⟨le,ifZero⟩
  by_cases e : b = 0
  · subst b
    exact w.2.1.weaken (ifZero rfl)
  exact (w.2.2.mono (by omega)).weaken le

theorem Witness.depth (w : Witness F) (b : Nat) : Four F b ∧ ¬Three F b := by
  refine ⟨w.2.1.four.mono (Nat.zero_le _),fun h => ?_⟩
  have plain := Minimum.short le_rfl (Minimum.within_three.mpr h)
  obtain ⟨L,U,V,act⟩ := Minimum.within_three.mp (plain.within 0)
  have drop : FourCost F 0 12 := by
    have cost (A : Layer (Fin 8 ⊕ Fin 0)) : A.cost ≤ 4 := by
      have bound := Finset.card_le_univ (Width.busy A)
      rw [Width.busy_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at bound
      omega
    refine ⟨L,U,V,.empty,act,?_⟩
    have z : (Layer.empty : Layer (Fin 8 ⊕ Fin 0)).cost = 0 := by
      simp [Layer.cost,Layer.edges,Layer.empty]
    have := cost L
    have := cost U
    have := cost V
    omega
  exact (by decide : ¬ 16 ≤ 12) (Register8.optimal w.1 drop)

theorem Witness.five (w : Witness F) : DataFiveCost F 12 := by
  obtain ⟨c,⟨L,U,E,V,R,act,cost⟩,le⟩ := w.2.2.eliminate_at_cap (k := 1)
    (fun j h => by
      by_contra bad
      have := ((w.curve j 15).mp h).2 (by omega)
      omega)
  exact ⟨L,U,E,V,R,act,by omega⟩

theorem Witness.gap (w : Witness F) : Gap F 15 :=
  ⟨0,1,w.2.1.four,w.2.2,fun h => (by decide : ¬16 ≤ 15) (Register8.optimal w.1 h)⟩

theorem minimum (N : Nat) :
    (∃ n ≤ N, ∃ (F : State (Fin n) → State (Fin n)) (g : Nat), Gap F g) ↔ 8 ≤ N := by
  constructor
  · rintro ⟨_,le,_,_,h⟩
    exact (small h).trans le
  intro le
  obtain ⟨F,h⟩ := witness
  exact ⟨8,le,F,15,h.gap⟩

theorem Witness.copies_cost (w : Witness F) (k b g : Nat) :
    FourCost (copies k F) b g ↔ 16*k - min k b ≤ g := by
  rw [staircase w.core (s := 1) w.curve, Nat.mul_comm k 15,
    Nat.mul_comm k (15+1),Nat.mul_one]
  omega

end Q1Grover.Borrowed.Tradeoff
