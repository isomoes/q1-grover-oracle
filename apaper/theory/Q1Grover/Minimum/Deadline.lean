import Q1Grover.Minimum.Model

/-! Depth as a deadline for lists of arbitrary matching layers. The zero
workspace formulation is equivalent to using the data wire type alone. -/
namespace Q1Grover.Borrowed.Minimum
open Ambient
variable {W : Type} {n b d k : Nat} {F : State (Fin n) → State (Fin n)}

noncomputable def applyLayers (ls : List (Layer W)) (s : State W) :=
  ls.foldl (fun x l => l.act x) s

def Within (F : State (Fin n) → State (Fin n)) (b d : Nat) : Prop :=
  ∃ ls : List (Layer (Fin n ⊕ Fin b)), ls.length ≤ d ∧
    ∀ s, applyLayers ls s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)

def Plain (F : State (Fin n) → State (Fin n)) (d : Nat) : Prop :=
  ∃ ls : List (Layer (Fin n)), ls.length ≤ d ∧ ∀ x, applyLayers ls x = F x

theorem Within.mono (h : Within F b d) (le : d ≤ k) : Within F b k :=
  let ⟨ls,t,eq⟩ := h
  ⟨ls,t.trans le,eq⟩

theorem Plain.mono (h : Plain F d) (le : d ≤ k) : Plain F k :=
  let ⟨ls,t,eq⟩ := h
  ⟨ls,t.trans le,eq⟩

theorem Plain.within (h : Plain F d) (b : Nat) : Within F b d := by
  obtain ⟨ls,t,act⟩ := h
  let lift := fun L : Layer (Fin n) => Combine.parallel L (Layer.empty (W := Fin b))
  refine ⟨ls.map lift,by simpa,fun s => ?_⟩
  rw [← act]
  clear act t
  induction ls generalizing s with
  | nil => funext i; cases i <;> rfl
  | cons l ls ih =>
    change applyLayers (ls.map lift) ((lift l).act s) = _
    rw [ih]
    simp only [lift,Combine.parallel_left,Combine.parallel_right,Layer.empty_act]
    rfl

theorem zero_iff : Within F 0 d ↔ Plain F d := by
  refine ⟨?_,fun h => h.within _⟩
  rintro ⟨ls,t,act⟩
  let p : (Fin n ⊕ Fin 0) ≃ Fin n :=
    ⟨Sum.elim id Fin.elim0,.inl,by rintro (i|i); rfl; exact Fin.elim0 i,fun _ => rfl⟩
  have rel (s : State (Fin n)) :
      applyLayers (ls.map (Combine.relabel p)) s ∘ p = applyLayers ls (s ∘ p) := by
    clear act t
    induction ls generalizing s with
    | nil => rfl
    | cons l ls ih =>
      change applyLayers (ls.map (Combine.relabel p)) ((Combine.relabel p l).act s) ∘ p = _
      rw [ih,Combine.relabel_act]
      rfl
  refine ⟨ls.map (Combine.relabel p),by simpa,fun s => funext fun i => ?_⟩
  exact congrFun ((rel s).trans (act _)) (.inl i)

theorem Legal.plain {w : Word n} (hw : Legal w) : Plain (eval w) w.length := by
  induction w with
  | nil => exact ⟨[],le_rfl,fun _ => rfl⟩
  | cons l w ih =>
    obtain ⟨L,_,eq⟩ := BorrowedExample.as_relation l (hw l (by simp))
    obtain ⟨ls,len,h⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    refine ⟨L::ls,by simpa using len,fun s => ?_⟩
    change applyLayers ls (L.act s) = _
    rw [h,eq]; rfl

private theorem add (ls : List (Layer W)) (x y : State W) :
    applyLayers ls (addBits x y) = addBits (applyLayers ls x) (applyLayers ls y) := by
  induction ls generalizing x y with
  | nil => rfl
  | cons l ls ih =>
    change applyLayers ls (l.act (addBits x y)) = _
    rw [Layer.act_addBits,ih]
    rfl

private theorem injective (ls : List (Layer W)) : Function.Injective (applyLayers ls) := by
  induction ls with
  | nil => exact fun _ _ h => h
  | cons l ls ih =>
    intro x y e
    have eq : l.act x = l.act y := ih e
    simpa using congrArg l.act eq

theorem Within.linear (h : Within F b d) :
    (∀ x y, F (addBits x y) = addBits (F x) (F y)) ∧ Function.Injective F := by
  obtain ⟨ls,_,act⟩ := h
  let put (x : State (Fin n)) := Sum.elim x (fun _ : Fin b => false)
  constructor
  · intro x y
    have eq := add ls (put x) (put y)
    rw [act,act,act] at eq
    exact funext fun i => congrFun eq (.inl i)
  intro x y eq
  have same : applyLayers ls (put x) = applyLayers ls (put y) := by
    rw [act,act]
    exact congrArg (fun z => put z) eq
  exact funext fun i => congrFun (injective ls same) (.inl i)

theorem Within.padded (h : Within F b d) :
    ∃ ls : List (Layer (Fin n ⊕ Fin b)), ls.length = d ∧
      ∀ s, applyLayers ls s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr) := by
  obtain ⟨ls,t,act⟩ := h
  refine ⟨ls ++ List.replicate (d - ls.length) .empty,by simp; omega,fun s => ?_⟩
  rw [← act,applyLayers,List.foldl_append]
  generalize (d - ls.length) = i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ,List.foldl_cons,Layer.empty_act]
    exact ih

theorem within_three : Within F b 3 ↔ Three F b := by
  constructor
  · intro h
    obtain ⟨ls,t,act⟩ := h.padded
    match ls with
    | [l,u,v] => exact ⟨l,u,v,fun s => by rw [run,Layer.empty_act]; exact act s⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at t
  rintro ⟨l,u,v,act⟩
  simp only [run,Layer.empty_act] at act
  exact ⟨[l,u,v],le_rfl,act⟩

theorem within_four : Within F b 4 ↔ Four F b := by
  constructor
  · intro h
    obtain ⟨ls,t,act⟩ := h.padded
    match ls with
    | [l,u,v,r] => exact ⟨l,u,v,r,act⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at t
  rintro ⟨l,u,v,r,act⟩
  exact ⟨[l,u,v,r],le_rfl,act⟩

theorem within_five : Within F b 5 ↔ Five F b := by
  constructor
  · intro h
    obtain ⟨ls,t,act⟩ := h.padded
    match ls with
    | [l,u,m,v,r] => exact ⟨l,u,m,v,r,act⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at t
  rintro ⟨l,u,m,v,r,act⟩
  exact ⟨[l,u,m,v,r],le_rfl,act⟩

private theorem drop_three {L U V : Layer (Fin n ⊕ Fin b)}
    (act : ∀ s, V.act (U.act (L.act s)) = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr))
    (x : State (Fin n)) :
    (BorrowedExample.induced Sum.inl_injective V).act
      ((BorrowedExample.induced Sum.inl_injective U).act
        ((BorrowedExample.induced Sum.inl_injective L).act x)) = F x := by
  have eq (s) : run L U V .empty s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr) := by
    rw [run,Layer.empty_act,act]
  obtain ⟨f,i,h,_⟩ := contract eq
  let s := Sum.elim x (fun _ : Fin b => false)
  have a := h s
  rw [three_delete f i,run,Layer.empty_act] at a
  change (V.restrict (BorrowedExample.dataWires Sum.inl)).act
      ((U.restrict (BorrowedExample.dataWires Sum.inl)).act
        ((L.restrict (BorrowedExample.dataWires Sum.inl)).act s)) ∘ Sum.inl = F x at a
  rw [BorrowedExample.induced_act Sum.inl_injective,
    BorrowedExample.induced_act Sum.inl_injective,
    BorrowedExample.induced_act Sum.inl_injective] at a
  exact a

/-- The deletion lemma preserves deadlines shorter than three as well. -/
theorem short (hd : d ≤ 3) (h : Within F b d) : Plain F d := by
  obtain ⟨ls,t,act⟩ := h
  have len := t.trans hd
  refine ⟨ls.map (BorrowedExample.induced Sum.inl_injective),by simpa,?_⟩
  have empty (x : State (Fin n)) : (BorrowedExample.induced Sum.inl_injective
      (Layer.empty (W := Fin n ⊕ Fin b))).act x = x := by
    funext i
    exact Layer.keep (fun ⟨_,g⟩ => g.elim) _
  match ls with
  | [] => exact fun x => funext fun i => congrFun (act (Sum.elim x (fun _ => false))) (.inl i)
  | [l] =>
    have eq := drop_three (F := F) (L := l) (U := .empty) (V := .empty)
      (fun s => by rw [Layer.empty_act,Layer.empty_act]; exact act s)
    simp only [empty] at eq
    exact eq
  | [l,u] =>
    have eq := drop_three (F := F) (L := l) (U := u) (V := .empty)
      (fun s => by rw [Layer.empty_act]; exact act s)
    simp only [empty] at eq
    exact eq
  | [l,u,v] => exact drop_three (L := l) (U := u) (V := v) act
  | _::_::_::_::_ => simp at len

end Q1Grover.Borrowed.Minimum
