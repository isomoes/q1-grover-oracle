import Q1Grover.Projection.Sum
import Q1Grover.Tradeoff.Curve
import Q1Grover.BorrowedCopies

/-! A single feasibility predicate for any depth, any gate cap and any
number of borrowed positions. A four-layer curve and a matching projected
bound suffice to determine all three parameters on arbitrary powers. -/
namespace Q1Grover.Borrowed.Projection
open Minimum Ambient DirectSum Tradeoff
noncomputable section

variable {I : Type} [Fintype I] {n b d g m k : Nat} {F : State I → State I}

def Feasible (F : State I → State I) (b d g : Nat) : Prop :=
  ∃ ls : List (Layer (I ⊕ Fin b)), ls.length ≤ d ∧ price ls ≤ g ∧
    ∀ s, applyLayers ls s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)

theorem Bound.necessary (lo : Bound F m) (sol : Feasible F b d g) : m ≤ g := by
  obtain ⟨ls,_,cost,eq⟩ := sol
  exact ((lo.extend (Fin b)).lower (ls := ls) eq).trans cost

private theorem padded (h : Feasible F b d g) {horizon : Nat} (le : d ≤ horizon) :
    ∃ ls : List (Layer (I ⊕ Fin b)), ls.length = horizon ∧ price ls ≤ g ∧
      ∀ s, applyLayers ls s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr) := by
  obtain ⟨ls,len,cost,act⟩ := h
  refine ⟨ls ++ List.replicate (horizon - ls.length) .empty,by simp; omega,?_,?_⟩
  · have z : (Layer.empty (W := I ⊕ Fin b)).cost = 0 := by
      simp [Layer.cost,Layer.edges,Layer.empty]
    simpa [price,List.map_replicate,z] using cost
  intro s
  rw [← act,applyLayers,List.foldl_append]
  generalize (horizon - ls.length) = i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ,List.foldl_cons,Layer.empty_act]
    exact ih

theorem four_iff : Feasible F b 4 g ↔ FourCost F b g := by
  constructor
  · intro h
    obtain ⟨ls,len,cost,act⟩ := padded h le_rfl
    match ls with
    | [l,u,v,r] => exact ⟨l,u,v,r,act,by simpa [price,Nat.add_assoc] using cost⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  rintro ⟨l,u,v,r,act,cost⟩
  exact ⟨[l,u,v,r],le_rfl,by simpa [price,Nat.add_assoc] using cost,act⟩

private theorem empty_copies (F : State I → State I) (b d g : Nat) :
    Feasible (copies 0 F) b d g := by
  refine ⟨[],Nat.zero_le _,Nat.zero_le _,fun s => ?_⟩
  funext w
  rcases w with ⟨i,_⟩|j
  · exact Fin.elim0 i
  rfl

variable {H : State (Fin n) → State (Fin n)}

private theorem five_upper (upper : DataFiveCost H m) (le : 5 ≤ d) (cost : k*m ≤ g) :
    Feasible (copies k H) b d g := by
  obtain ⟨L,U,E,V,R,act,cap⟩ := upper
  let e := fun i : Fin k => fun j : Fin n => (Sum.inl (i,j) : (Fin k × Fin n) ⊕ Fin b)
  have dis : Copies.DisjointCopies e := fun _ _ _ _ eq => Prod.mk.inj (Sum.inl.inj eq)
  let P := Copies.parallel dis
  refine ⟨[P L,P U,P E,P V,P R],le,?_,fun s => ?_⟩
  · have t := (Nat.mul_le_mul_left k cap).trans cost
    simpa [price,P,Copies.parallel_cost,Nat.mul_add,Nat.add_assoc] using t
  change (P R).act ((P V).act ((P E).act ((P U).act ((P L).act s)))) = _
  funext w
  rcases w with ⟨i,j⟩|a
  · have t : (P R).act ((P V).act ((P E).act ((P U).act ((P L).act s)))) ∘ e i =
        H (s ∘ e i) := by
      simp only [P,Copies.local_act,act]
    exact congrFun t j
  have no (i : Fin k) (j : Fin n) : e i j ≠ .inr a := by simp [e]
  simp only [P,Copies.off_act dis no,Sum.elim_inr,Function.comp_apply]

theorem full_curve (c : Curve H m) (lo : Bound H (m-3)) (k b d g : Nat) :
    Feasible (copies k H) b d g ↔
      k = 0 ∨ (d = 4 ∧ k*(m+1) - min k b ≤ g) ∨ (5 ≤ d ∧ k*(m-3) ≤ g) := by
  constructor
  · intro h
    by_cases zero : k = 0
    · exact .inl zero
    right
    by_cases late : 5 ≤ d
    · exact .inr ⟨late,(lo.repeat k).necessary h⟩
    by_cases eq : d = 4
    · subst d
      exact .inl ⟨rfl,(c.copies_cost k b g).mp (four_iff.mp h)⟩
    obtain ⟨ls,len,_,act⟩ := padded h (show d ≤ 3 by omega)
    exfalso
    apply (c.copies_depth (by omega : 0 < k) b).2
    match ls with
    | [l,u,v] => exact ⟨l,u,v,fun s => by rw [run,Layer.empty_act]; exact act s⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  rintro (rfl|⟨rfl,le⟩|⟨late,le⟩)
  · exact empty_copies _ _ _ _
  · exact four_iff.mpr ((c.copies_cost _ _ _).mpr le)
  obtain ⟨a,upper,save⟩ := c.five
  exact five_upper upper late ((Nat.mul_le_mul_left k (by omega : a ≤ m-3)).trans le)

end
end Q1Grover.Borrowed.Projection
