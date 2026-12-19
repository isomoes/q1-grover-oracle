import Q1Grover.BorrowedBudgets

/-! Relabeling and disjoint parallel composition preserve gate budgets.
Keep the cost witness tied to the same action as the external-wire bound. -/
namespace Q1Grover.Borrowed
open Ambient Combine

variable {I J : Type} [Fintype I] [Fintype J]
  {F : State I → State I} {G : State J → State J} {n m k l g h : Nat}

theorem Combine.relabel_cost (p : I ≃ J) (A : Layer I) :
    (relabel p A).cost = A.cost := by
  apply Nat.le_antisymm
  · exact map_cost p.symm.injective (fun _ _ gate => gate)
  exact map_cost p.injective (fun _ _ gate => by simpa [relabel] using gate)

theorem Combine.parallel_cost_le (A : Layer I) (B : Layer J) :
    (parallel A B).cost ≤ A.cost + B.cost := by
  classical
  let f : I × I → (I ⊕ J) × (I ⊕ J) := fun x => (.inl x.1,.inl x.2)
  let t : J × J → (I ⊕ J) × (I ⊕ J) := fun x => (.inr x.1,.inr x.2)
  have sub : (parallel A B).edges ⊆ A.edges.image f ∪ B.edges.image t := by
    rintro ⟨i|i,j|j⟩ mem
    all_goals rw [Layer.mem_edges] at mem
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(i,j),Layer.mem_edges.mpr mem,rfl⟩)
    · contradiction
    · contradiction
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i,j),Layer.mem_edges.mpr mem,rfl⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

theorem Ambient.FourCost.rename (f : FourCost F k g) (p : I ≃ J) :
    FourCost (fun t => F (t ∘ p) ∘ p.symm) k g := by
  obtain ⟨L,U,V,R,act,cost⟩ := f
  let e := Equiv.sumCongr p (Equiv.refl (Fin k))
  refine ⟨relabel e L,relabel e U,relabel e V,relabel e R,fun s => ?_,by
    simpa only [relabel_cost] using cost⟩
  funext w
  obtain ⟨i,rfl⟩ := e.surjective w
  change (run _ _ _ _ s ∘ e) i = _
  rw [run,relabel_act,relabel_act,relabel_act,relabel_act,← run,act]
  cases i with
  | inl j =>
    change F ((s ∘ Sum.inl) ∘ p) j = F ((s ∘ Sum.inl) ∘ p) (p.symm (p j))
    rw [p.symm_apply_apply]
  | inr => rfl

theorem Ambient.FourCost.tensor (f : FourCost F k g) (q : FourCost G l h) :
    FourCost (Combine.tensor F G) (k+l) (g+h) := by
  obtain ⟨L,U,V,R,left,cost⟩ := f
  obtain ⟨M,X,Y,T,right,other⟩ := q
  let p := layout I J k l
  refine ⟨relabel p (parallel L M),relabel p (parallel U X),
    relabel p (parallel V Y),relabel p (parallel R T),fun s => ?_,?_⟩
  · funext w
    obtain ⟨i,rfl⟩ := p.surjective w
    change (run _ _ _ _ s ∘ p) i = _
    rw [run,relabel_act,relabel_act,relabel_act,relabel_act]
    cases i with
    | inl i =>
      change (Layer.act (parallel R T) _ ∘ Sum.inl) i = _
      rw [parallel_left,parallel_left,parallel_left,parallel_left,← run,left]
      cases i <;> rfl
    | inr i =>
      change (Layer.act (parallel R T) _ ∘ Sum.inr) i = _
      rw [parallel_right,parallel_right,parallel_right,parallel_right,← run,right]
      cases i <;> rfl
  simp only [relabel_cost]
  have := parallel_cost_le L M
  have := parallel_cost_le U X
  have := parallel_cost_le V Y
  have := parallel_cost_le R T
  omega

namespace Combine

def CostBlock (n k g : Nat) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (F : State I → State I),
    Fintype.card I = n ∧ Hard F k ∧ FourCost F k g

theorem Block.with_capacity (a : Block n k) : CostBlock n k (2*(n+k)) := by
  obtain ⟨I,fi,F,size,f⟩ := a
  obtain ⟨L,U,V,R,act⟩ := f.upper
  refine ⟨I,fi,F,size,f,L,U,V,R,act,?_⟩
  have cap := GateBound.capacity (fun _ => True) L U V R
  simpa [Width.dataCount,usedBorrowed,Fintype.card_sum,size] using cap

theorem CostBlock.add (a : CostBlock n k g) (b : CostBlock m l h) :
    CostBlock (n+m) (k+l) (g+h) := by
  obtain ⟨I,fi,F,si,f,c⟩ := a
  obtain ⟨J,fj,G,sj,q,d⟩ := b
  exact ⟨I ⊕ J,inferInstance,tensor F G,by rw [Fintype.card_sum,si,sj],f.add q,c.tensor d⟩

theorem CostBlock.family (a : CostBlock n k g) :
    ∃ F : State (Fin n) → State (Fin n), (∀ b, Four F b ↔ k ≤ b) ∧ FourCost F k g := by
  obtain ⟨I,fi,F,size,f,c⟩ := a
  let p := Fintype.equivFinOfCardEq size
  refine ⟨_,fun b => ?_,c.rename p⟩
  rw [← f.four_iff]
  refine ⟨?_,fun t => t.rename p⟩
  intro t
  have cancel (s : State I) : (s ∘ p.symm) ∘ p = s := by funext i; simp
  simpa only [Equiv.symm_symm,cancel] using t.rename p.symm

end Combine
end Q1Grover.Borrowed
