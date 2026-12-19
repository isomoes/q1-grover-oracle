import Q1Grover.BorrowedSharpCheck
import Q1Grover.BorrowedAllocation
import Q1Grover.BorrowedCombineUpper

/-! A five-wire witness for the three-gate penalty per required relay.
Data-only implementations need at least nine gates; one borrowed wire
permits four layers of three gates each. -/
namespace Q1Grover.Borrowed.Sharp

open BorrowedExample (as_relation five stepBit)
open BorrowedExample.FiveCost (serialize)

theorem data_lower (L U E V R : Layer (Fin 5))
    (eq : ∀ s, R.act (V.act (E.act (U.act (L.act s)))) = target s) :
    9 ≤ L.cost + U.cost + E.cost + V.cost + R.cost := by
  obtain ⟨l,hl,lc,ls⟩ := serialize L
  obtain ⟨u,hu,uc,us⟩ := serialize U
  obtain ⟨e,he,ec,es⟩ := serialize E
  obtain ⟨v,hv,vc,vs⟩ := serialize V
  obtain ⟨r,hr,rc,rs⟩ := serialize R
  have legal := (((hl.append hu).append he).append hv).append hr
  have app (x : State (Fin 5)) (a b : BorrowedExample.Layer 5) :
      stepBit x (a ++ b) = stepBit (stepBit x a) b := List.foldl_append
  have bound := serial_lower legal (by intro s; simp only [app,ls,us,es,vs,rs,eq])
  simpa only [List.length_append,lc,uc,ec,vc,rc] using bound

private theorem capacity {W : Type} [Fintype W] (M : Layer W) :
    M.cost + M.cost ≤ Fintype.card W := by
  classical
  have dis : Disjoint (Finset.univ.filter M.Source) (Finset.univ.filter M.Target) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨_,g⟩ := (Finset.mem_filter.mp hi).2
    exact Layer.not_target g (Finset.mem_filter.mp ht).2
  have le := Finset.card_le_univ ((Finset.univ.filter M.Source) ∪ (Finset.univ.filter M.Target))
  rw [Finset.card_union_of_disjoint dis,M.source_card,M.target_card] at le
  exact le

theorem no_four (L U V R : Layer (Fin 5)) : ¬ (∀ s, run L U V R s = target s) := by
  intro eq
  have h := data_lower L U .empty V R (by simpa only [Layer.empty_act,run] using eq)
  have bound (M : Layer (Fin 5)) : M.cost ≤ 2 := by
    have := capacity M
    rw [Fintype.card_fin] at this
    omega
  have z : (Layer.empty : Layer (Fin 5)).cost = 0 := by simp [Layer.cost,Layer.edges,Layer.empty]
  have := bound L
  have := bound U
  have := bound V
  have := bound R
  omega

private abbrev W := Fin 5 ⊕ Fin 1
private def output (s : State W) := Sum.elim (target (s ∘ Sum.inl)) (s ∘ Sum.inr)

private def table : List (BorrowedExample.Layer 6) :=
  [[(0,2),(3,4),(5,1)],[(2,1),(3,0),(4,5)],[(2,0),(4,3),(5,1)],[(0,3),(1,2),(4,5)]]

private def label (a b c d e y : Bool) : State W :=
  Sum.elim (five a b c d e) (fun _ => y)

private def order : Fin 6 ≃ W := (finSumFinEquiv (m := 5) (n := 1)).symm

set_option maxHeartbeats 2000000 in
private theorem table_correct (s : State W) :
    BorrowedExample.run (s ∘ order) table = output s ∘ order := by
  have test : ∀ a b c d e y : Bool, ∀ i : Fin 6,
      BorrowedExample.run (label a b c d e y ∘ order) table i =
        output (label a b c d e y) (order i) := by decide +kernel
  have eta : label (s (.inl 0)) (s (.inl 1)) (s (.inl 2)) (s (.inl 3))
      (s (.inl 4)) (s (.inr 0)) = s := by
    funext i
    rcases i with i|i <;> fin_cases i <;> rfl
  rw [← eta]
  exact funext (test _ _ _ _ _ _)

theorem borrowed_upper : ∃ L U V R : Layer (Fin 5 ⊕ Fin 1),
    (∀ s, run L U V R s = Sum.elim (target (s ∘ Sum.inl)) (s ∘ Sum.inr)) ∧
    L.cost + U.cost + V.cost + R.cost ≤ 12 := by
  obtain ⟨L,_,l⟩ := as_relation (n := 6) [(0,2),(3,4),(5,1)] (by decide)
  obtain ⟨U,_,u⟩ := as_relation (n := 6) [(2,1),(3,0),(4,5)] (by decide)
  obtain ⟨V,_,v⟩ := as_relation (n := 6) [(2,0),(4,3),(5,1)] (by decide)
  obtain ⟨R,_,r⟩ := as_relation (n := 6) [(0,3),(1,2),(4,5)] (by decide)
  let move := Combine.relabel order
  refine ⟨move L,move U,move V,move R,?_,?_⟩
  · intro s
    have act : run (move L) (move U) (move V) (move R) s ∘ order = output s ∘ order := by
      simp only [run,move,Combine.relabel_act,r,v,u,l]
      exact table_correct s
    funext w
    obtain ⟨i,rfl⟩ := order.surjective w
    exact congrFun act i
  have bound (M : Layer W) : M.cost ≤ 3 := by
    have := capacity M
    simp only [W,Fintype.card_sum,Fintype.card_fin] at this
    omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound _) (bound _)) (bound _)) (bound _)

end Q1Grover.Borrowed.Sharp
