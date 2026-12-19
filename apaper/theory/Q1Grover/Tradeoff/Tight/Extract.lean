import Q1Grover.Tradeoff.Threshold
import Q1Grover.Tradeoff.Tight.Local

/-! One indispensable relay at a gate cap, with a choice of normal form
that rules out all cost-preserving shifts to the outer layers. -/
namespace Q1Grover.Borrowed.Tradeoff.Tight
open Width Layer Width.Six Two Ambient Classical

variable {n g : Nat} {F : State (Fin n) → State (Fin n)}

/-- Extract the one-relay frame without assuming a numerical overlap bound.
The equality of actions includes strict restoration on the borrowed input. -/
theorem extract (h : Step F 1 g) :
    ∃ L U V R A B : Layer (Fin n ⊕ Fin 1),
      Form data L U V R A B ∧ A.cost + B.cost = 1 ∧
      L.cost + U.cost + V.cost + R.cost + 4 ≤ g ∧
      full L U V R A B = (fun s => Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)) ∧
      ∃ x y p q a b : Fin n ⊕ Fin 1, Frame L U V R x y p q a b ∧
        ∀ ⦃i j⦄, A.gate i j ∨ B.gate i j → (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  obtain ⟨_,_,⟨L,U,V,R,act,cost⟩,no⟩ := h
  change ¬FourCost F 0 g at no
  obtain ⟨rest,ind,eq,_⟩ := contract act
  have wires : borrowedCount (@data n 1) = 1 := by
    have a : dataCount (@data n 1) + borrowedCount (@data n 1) = Fintype.card (Fin n ⊕ Fin 1) :=
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) data).trans Finset.card_univ
    rw [count_data,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at a
    omega
  have lower {X Y Z T : Layer (Fin n ⊕ Fin 1)} (same : run X Y Z T = run L U V R)
      (c : X.cost + Y.cost + Z.cost + T.cost ≤ g) :
      1 ≤ (usedBorrowed data X Y Z T).card := by
    by_contra bad
    exact no (pack_cost (D := data) Sum.inl_injective (fun _ => Iff.rfl)
      (same.symm ▸ rest) (by rw [same]; exact eq) c (by omega))
  obtain ⟨A,B,e,same,_,_,le⟩ := Expansion.reexpand_cost rest ind
  have width := lower same (le.trans cost)
  rw [e.width] at width
  have one := le_antisymm (e.capacity.trans_eq wires) width
  have cap := le.trans cost
  rw [e.gate_count] at cap
  have f := ofExpansion e
  have action := (funext e.correct).symm.trans same
  let P := L.restrict data
  let Q := (U.diff V).restrict data
  let S := (V.diff U).restrict data
  let T := R.restrict data
  change P.cost + Q.cost + S.cost + T.cost + _ ≤ g at cap
  have o : Optimal data P Q S T A B := by
    intro X Y Z H C D form a sum
    by_contra bad
    let p := form.allocate ((Nat.le_of_not_ge bad).trans e.capacity)
    have b := lower ((funext p.correct).trans (a.symm.trans action))
      (by rw [p.gate_count]; omega)
    rw [p.width] at b
    omega
  obtain ⟨X,Y,Z,H,f',o',m,eq',c⟩ := minimize o f
  exact ⟨X,Y,Z,H,A,B,f',one,by omega,eq'.trans (action.trans (funext act)),
    localFrame o' f' m one⟩

end Q1Grover.Borrowed.Tradeoff.Tight
