import Q1Grover.BorrowedCombineModel
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum

/-! Parallel layers on disjoint wire types, followed by a common relabeling. -/

namespace Q1Grover.Borrowed.Combine

variable {I J W : Type} {k l : Nat}

def parallel (A : Layer I) (B : Layer J) : Layer (I ⊕ J) where
  gate
    | .inl i, .inl j => A.gate i j
    | .inr i, .inr j => B.gate i j
    | _, _ => False
  out_eq := by
    rintro (i|i) (j|j) (m|m) h g <;> try contradiction
    · exact congrArg Sum.inl (A.out_eq h g)
    · exact congrArg Sum.inr (B.out_eq h g)
  in_eq := by
    rintro (i|i) (j|j) (m|m) h g <;> try contradiction
    · exact congrArg Sum.inl (A.in_eq h g)
    · exact congrArg Sum.inr (B.in_eq h g)
  separate := by
    rintro (i|i) (j|j) (m|m) h g <;> try contradiction
    · exact A.separate h g
    · exact B.separate h g

def relabel (p : I ≃ W) (A : Layer I) : Layer W where
  gate i j := A.gate (p.symm i) (p.symm j)
  out_eq h g := p.symm.injective (A.out_eq h g)
  in_eq h g := p.symm.injective (A.in_eq h g)
  separate h g := A.separate h g

private theorem project_act {e : I → W} {A : Layer I} {B : Layer W}
    (hit : ∀ i j, A.gate i j → B.gate (e i) (e j))
    (back : ∀ j, B.Target (e j) → A.Target j) (s : State W) :
    B.act s ∘ e = A.act (s ∘ e) := by
  funext j
  rw [Function.comp_apply]
  by_cases ht : A.Target j
  · obtain ⟨i,g⟩ := ht
    rw [Layer.hit (hit i j g), Layer.hit g]
    rfl
  rw [Layer.keep ht, Layer.keep (fun h => ht (back j h))]
  rfl

theorem parallel_left (A : Layer I) (B : Layer J) (s : State (I ⊕ J)) :
    (parallel A B).act s ∘ Sum.inl = A.act (s ∘ Sum.inl) := by
  apply project_act
  · exact fun _ _ g => g
  rintro j ⟨i|i,g⟩
  · exact ⟨i,g⟩
  contradiction

theorem parallel_right (A : Layer I) (B : Layer J) (s : State (I ⊕ J)) :
    (parallel A B).act s ∘ Sum.inr = B.act (s ∘ Sum.inr) := by
  apply project_act
  · exact fun _ _ g => g
  rintro j ⟨i|i,g⟩
  · contradiction
  exact ⟨i,g⟩

theorem relabel_act (p : I ≃ W) (A : Layer I) (s : State W) :
    (relabel p A).act s ∘ p = A.act (s ∘ p) := by
  apply project_act
  · intro i j g
    simpa [relabel] using g
  rintro j ⟨w,g⟩
  exact ⟨p.symm w, by simpa [relabel] using g⟩

def layout (I J : Type) (k l : Nat) :
    (I ⊕ Fin k) ⊕ (J ⊕ Fin l) ≃ (I ⊕ J) ⊕ Fin (k + l) :=
  (Equiv.sumSumSumComm I (Fin k) J (Fin l)).trans
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)

theorem Hard.parallel_upper {F : State I → State I} {G : State J → State J}
    (f : Hard F k) (g : Hard G l) :
    ∃ L U V R : Layer ((I ⊕ J) ⊕ Fin (k + l)), ∀ s,
      run L U V R s = Sum.elim (tensor F G (s ∘ Sum.inl)) (s ∘ Sum.inr) := by
  obtain ⟨L,U,V,R,h⟩ := f.upper
  obtain ⟨M,X,Y,T,q⟩ := g.upper
  let p := layout I J k l
  refine ⟨relabel p (parallel L M),relabel p (parallel U X),
    relabel p (parallel V Y),relabel p (parallel R T),fun s => ?_⟩
  apply funext
  intro w
  obtain ⟨i,rfl⟩ := p.surjective w
  change (run _ _ _ _ s ∘ p) i = _
  rw [run, relabel_act, relabel_act, relabel_act, relabel_act]
  cases i with
  | inl i =>
    change (Layer.act (parallel R T) _ ∘ Sum.inl) i = _
    rw [parallel_left,parallel_left,parallel_left,parallel_left,← run,h]
    cases i <;> rfl
  | inr i =>
    change (Layer.act (parallel R T) _ ∘ Sum.inr) i = _
    rw [parallel_right,parallel_right,parallel_right,parallel_right,← run,q]
    cases i <;> rfl

end Q1Grover.Borrowed.Combine
