import Q1Grover.Minimum.Model

/-! Symmetries of matching words and five-layer realizations with borrowed wires. -/
namespace Q1Grover.Borrowed.Minimum

open BorrowedExample (Matching endpoints stepBit as_relation)
open Combine (parallel parallel_left parallel_right relabel relabel_act)

variable {n b : Nat} {w : Word n}

private theorem mapped_matching {l : BorrowedExample.Layer n} (hl : Matching l)
    (p : Fin n ≃ Fin n) (d : Bool) :
    Matching (l.map fun (i,j) => if d then (p j,p i) else (p i,p j)) := by
  suffices (endpoints (l.map fun (i,j) => if d then (p j,p i) else (p i,p j))).Perm
      ((endpoints l).map p) from this.nodup_iff.mpr (hl.map p.injective)
  clear hl
  induction l with
  | nil => exact .nil
  | cons g l ih =>
    obtain ⟨i,j⟩ := g
    cases d
    · exact .cons (p i) (.cons (p j) ih)
    · exact (List.Perm.swap (p i) (p j) _).trans (.cons (p i) (.cons (p j) ih))

private theorem legal_reverse (hw : Legal w) : Legal w.reverse :=
  fun l hl => hw l (List.mem_reverse.mp hl)

theorem twist_legal (hw : Legal w) (p : Fin n ≃ Fin n) (r d : Bool) :
    Legal (twist w p r d) := by
  intro l hl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  apply mapped_matching _ p d
  split at ha
  · exact legal_reverse hw a ha
  · exact hw a ha

private theorem eval_append (u v : Word n) (x : State (Fin n)) :
    eval (u ++ v) x = eval v (eval u x) := List.foldl_append

theorem reverse_eval (hw : Legal w) (x : State (Fin n)) :
    eval w.reverse (eval w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨A,_,act⟩ := as_relation l (hw l (by simp))
    rw [List.reverse_cons, eval_append]
    change stepBit (eval w.reverse (eval w (stepBit x l))) l = x
    rw [ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)), ← act, ← act, Layer.inv]

variable {L U E V R : Layer (Fin n ⊕ Fin b)}

private theorem undo_act (hw : Legal w)
    (act : ∀ s, R.act (V.act (E.act (U.act (L.act s)))) =
      Sum.elim (eval w.reverse (s ∘ Sum.inl)) (s ∘ Sum.inr)) (s : State (Fin n ⊕ Fin b)) :
    L.act (U.act (E.act (V.act (R.act s)))) = Sum.elim (eval w (s ∘ Sum.inl)) (s ∘ Sum.inr) := by
  let t := Sum.elim (eval w (s ∘ Sum.inl)) (s ∘ Sum.inr)
  have eq : R.act (V.act (E.act (U.act (L.act t)))) = s := by
    rw [act]
    change Sum.elim (eval w.reverse (eval w (s ∘ Sum.inl))) (s ∘ Sum.inr) = s
    rw [reverse_eval hw]
    funext i
    cases i <;> rfl
  change L.act (U.act (E.act (V.act (R.act s)))) = t
  conv => lhs; rw [← eq]
  simp

private theorem five_reverse (hw : Legal w) (h : Ambient.Five (eval w.reverse) b) :
    Ambient.Five (eval w) b := by
  obtain ⟨L,U,E,V,R,act⟩ := h
  exact ⟨R,V,E,U,L,undo_act hw act⟩

def flipWord (w : Word n) : Word n := w.map (List.map Prod.swap)

theorem flip_twice (w : Word n) : flipWord (flipWord w) = w := by
  simp [flipWord,List.map_map,Function.comp_def]

private theorem flip_legal (hw : Legal w) : Legal (flipWord w) :=
  twist_legal hw (Equiv.refl _) false true

private theorem layer_eq {W : Type} {A B : Layer W}
    (h : ∀ i j, A.gate i j ↔ B.gate i j) : A = B := by
  have gates : A.gate = B.gate := funext fun i => funext fun j => propext (h i j)
  cases A
  cases B
  cases gates
  rfl

private theorem flip_layer {l : BorrowedExample.Layer n} (hl : Matching l) :
    ∃ A : Layer (Fin n), (∀ x, A.act x = stepBit x l) ∧
      ∀ x, A.dual.act x = stepBit x (l.map Prod.swap) := by
  obtain ⟨A,g,a⟩ := as_relation l hl
  obtain ⟨B,k,c⟩ := as_relation (l.map Prod.swap) (mapped_matching hl (Equiv.refl _) true)
  have eq : A.dual = B := by
    apply layer_eq
    intro i j
    change A.gate j i ↔ _
    rw [g,k,List.mem_map]
    constructor
    · exact fun h => ⟨(j,i),h,rfl⟩
    rintro ⟨⟨u,v⟩,m,h⟩
    cases h
    exact m
  exact ⟨A,a,eq.symm ▸ c⟩

private def extend (w : Word n) (s : State (Fin n ⊕ Fin b)) : State (Fin n ⊕ Fin b) :=
  Sum.elim (eval w (s ∘ Sum.inl)) (s ∘ Sum.inr)

private theorem extend_nil (s : State (Fin n ⊕ Fin b)) : extend [] s = s := by
  funext i
  cases i <;> rfl

private theorem extend_cons {l : BorrowedExample.Layer n} {A : Layer (Fin n)}
    (a : ∀ x, A.act x = stepBit x l) (s : State (Fin n ⊕ Fin b)) :
    extend (l :: w) s = extend w ((parallel A .empty).act s) := by
  unfold extend
  rw [parallel_left, parallel_right, Layer.empty_act, a]
  rfl

private theorem extend_snoc {l : BorrowedExample.Layer n} {A : Layer (Fin n)}
    (a : ∀ x, A.act x = stepBit x l) (s : State (Fin n ⊕ Fin b)) :
    extend (w ++ [l]) s = (parallel A .empty).act (extend w s) := by
  funext i
  cases i with
  | inl i =>
    rw [← Function.comp_apply (f := (parallel A .empty).act (extend w s)) (g := Sum.inl),
      parallel_left, a]
    simp only [extend, eval_append]
    rfl
  | inr i =>
    exact ((congrFun (parallel_right A .empty (extend w s)) i).trans
      (congrFun (Layer.empty_act _) i)).symm

/-- On the full wire type, the transpose reverses time and exchanges endpoints. -/
private theorem transpose_coeff (hw : Legal w) {f : State (Fin n ⊕ Fin b) → Bool}
    (hf : LinearBit f) :
    extend w (f ∘ pulse) = (f ∘ extend (flipWord w).reverse) ∘ pulse := by
  induction w generalizing f with
  | nil =>
    change extend [] _ = (f ∘ extend []) ∘ pulse
    rw [extend_nil, show extend (n := n) (b := b) [] = id from funext extend_nil]
    rfl
  | cons l w ih =>
    obtain ⟨A,a,c⟩ := flip_layer (hw l (by simp))
    let B := parallel A.dual (Layer.empty (W := Fin b))
    have eq : B.dual = parallel A .empty := by
      apply layer_eq
      rintro (i|i) (j|j) <;> rfl
    rw [extend_cons a, ← eq, B.dual_coeff hf,
      ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)) (hf.pre B)]
    change _ = (f ∘ extend ((l.map Prod.swap :: flipWord w).reverse)) ∘ pulse
    rw [List.reverse_cons]
    funext i
    simp only [Function.comp_apply, extend_snoc c]
    rfl

/-- Reversing gate directions in the very same five matchings realizes
the dual data word, including the identity on the original workspace. -/
theorem dual_act (hw : Legal w)
    (act : ∀ s, R.act (V.act (E.act (U.act (L.act s)))) =
      Sum.elim (eval w (s ∘ Sum.inl)) (s ∘ Sum.inr)) (s : State (Fin n ⊕ Fin b)) :
    R.dual.act (V.dual.act (E.dual.act (U.dual.act (L.dual.act s)))) =
      Sum.elim (eval (flipWord w) (s ∘ Sum.inl)) (s ∘ Sum.inr) := by
  have inv := undo_act (L := L) (U := U) (E := E) (V := V) (R := R) (legal_reverse hw)
  rw [List.reverse_reverse] at inv
  obtain ⟨f,hf,coeff,_⟩ := outside_form (D := fun _ => False) s (by simp)
  change _ = extend (flipWord w) s
  rw [← coeff, transpose_coeff (flip_legal hw) hf, flip_twice, L.dual_coeff hf,
    U.dual_coeff (hf.pre L),E.dual_coeff ((hf.pre L).pre U),
    V.dual_coeff (((hf.pre L).pre U).pre E),R.dual_coeff ((((hf.pre L).pre U).pre E).pre V)]
  funext i
  simp only [Function.comp_apply, inv act, extend]

private theorem five_flip (hw : Legal w) (h : Ambient.Five (eval (flipWord w)) b) :
    Ambient.Five (eval w) b := by
  obtain ⟨L,U,E,V,R,act⟩ := h
  have eq := dual_act (flip_legal hw) act
  rw [flip_twice] at eq
  exact ⟨L.dual,U.dual,E.dual,V.dual,R.dual,eq⟩

private def renameWord (w : Word n) (p : Fin n ≃ Fin n) : Word n :=
  w.map (List.map fun (i,j) => (p i,p j))

private theorem rename_step (l : BorrowedExample.Layer n) (p : Fin n ≃ Fin n)
    (x : State (Fin n)) :
    stepBit x (l.map fun (i,j) => (p i,p j)) ∘ p = stepBit (x ∘ p) l := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨i,j⟩ := g
    simp only [List.map_cons, stepBit, List.foldl_cons] at ih ⊢
    rw [ih]
    congr 1
    funext k
    simp [beq_iff_eq]

private theorem rename_eval (p : Fin n ≃ Fin n) (x : State (Fin n)) :
    eval (renameWord w p) x ∘ p = eval w (x ∘ p) := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    change eval (renameWord w p) (stepBit x (l.map fun (i,j) => (p i,p j))) ∘ p =
      eval w (stepBit (x ∘ p) l)
    rw [ih, rename_step]

private theorem five_rename (p : Fin n ≃ Fin n) (h : Ambient.Five (eval (renameWord w p)) b) :
    Ambient.Five (eval w) b := by
  obtain ⟨L,U,E,V,R,act⟩ := h
  let q := Equiv.sumCongr p.symm (Equiv.refl (Fin b))
  refine ⟨relabel q L,relabel q U,relabel q E,relabel q V,relabel q R,fun s => ?_⟩
  apply q.surjective.injective_comp_right
  simp only [relabel_act, act]
  funext i
  cases i with
  | inr j => rfl
  | inl j =>
    have eq := rename_eval (w := w) p ((s ∘ q) ∘ Sum.inl)
    have cancel : ((s ∘ q) ∘ Sum.inl) ∘ p = s ∘ Sum.inl := by
      funext k
      simp [q]
    rw [cancel] at eq
    have at_j := congrFun eq (p.symm j)
    rw [Function.comp_apply, Equiv.apply_symm_apply] at at_j
    exact at_j

theorem five_untwist (hw : Legal w) (p : Fin n ≃ Fin n) (r d : Bool)
    (h : Ambient.Five (eval (twist w p r d)) b) : Ambient.Five (eval w) b := by
  let v := if r then w.reverse else w
  have hv : Legal v := by
    cases r
    · exact hw
    · exact legal_reverse hw
  have five : Ambient.Five (eval v) b := by
    cases d
    · exact five_rename p h
    apply five_flip hv
    apply five_rename p
    simpa [renameWord, flipWord, List.map_map, Function.comp_def, v, twist] using h
  cases r
  · exact five
  · exact five_reverse hw five

end Q1Grover.Borrowed.Minimum
