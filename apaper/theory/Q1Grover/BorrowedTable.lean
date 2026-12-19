import Q1Grover.BorrowedTableModel
import Q1Grover.BorrowedCombineUpper

/-! Four finite matching lists certify the full action and both sets of rows.
Data come first in the lists; the last `k` wires are borrowed. -/

namespace Q1Grover.Borrowed.Table

open Cut (Mask bits)
open BorrowedExample (Matching step stepBit as_relation column_run)

variable {n k m : Nat}

private def pack (x : Mask (Fin n)) (y : Mask (Fin k)) : Mask (Fin (n+k)) :=
  Sum.elim x y ∘ finSumFinEquiv.symm

private def flip (a : BorrowedExample.Layer m) := a.map Prod.swap

private abbrev legal (a : BorrowedExample.Layer m) :=
  Matching a ∧ Matching (flip a)

/-- Test the two block columns separately, then the data columns of the dual.
The last condition excludes only coordinates fixed in both directions. -/
abbrev Checks (matrix inverseTranspose : Mask (Fin n))
    (l u v r : BorrowedExample.Layer (n+k)) : Prop :=
  legal l ∧ legal u ∧ legal v ∧ legal r ∧
  (∀ i, [l,u,v,r].foldl step (pack (n := n) (k := k) basis (fun _ => 0)) i =
    pack matrix (fun _ : Fin k => 0) i) ∧
  (∀ i, [l,u,v,r].foldl step (pack (n := n) (k := k) (fun _ => 0) basis) i =
    pack (n := n) (k := k) (fun _ => 0) basis i) ∧
  (∀ i, [flip l,flip u,flip v,flip r].foldl step
    (pack (n := n) (k := k) basis (fun _ => 0)) i =
    pack inverseTranspose (fun _ : Fin k => 0) i) ∧
  ∀ i, matrix i ≠ basis i ∨ inverseTranspose i ≠ basis i

private theorem both (a : BorrowedExample.Layer m) (h : legal a) :
    ∃ A : Layer (Fin m), (∀ s, A.act s = stepBit s a) ∧
      ∀ s, A.dual.act s = stepBit s (flip a) := by
  obtain ⟨A,g,f⟩ := as_relation a h.1
  obtain ⟨B,d,t⟩ := as_relation (flip a) h.2
  have eq : A.dual.gate = B.gate := by
    funext i j
    apply propext
    change A.gate j i ↔ _
    rw [g,d,flip,List.mem_map]
    constructor
    · exact fun h => ⟨(j,i),h,rfl⟩
    rintro ⟨⟨x,y⟩,h,e⟩
    cases e
    exact h
  have e : A.dual = B := by cases A; cases B; simp_all [Layer.dual]
  exact ⟨A,f,by rw [e]; exact t⟩

private theorem transfer (l u v r : BorrowedExample.Layer (n+k))
    (L U V R : Layer (Fin (n+k)))
    (hl : ∀ s, L.act s = stepBit s l) (hu : ∀ s, U.act s = stepBit s u)
    (hv : ∀ s, V.act s = stepBit s v) (hr : ∀ s, R.act s = stepBit s r)
    (a c : Mask (Fin n)) (b d : Mask (Fin k))
    (h : ∀ i, [l,u,v,r].foldl step (pack a b) i = pack c d i) (j : Nat) :
    let move := Combine.relabel (finSumFinEquiv (m := n) (n := k)).symm
    run (move L) (move U) (move V) (move R) (Sum.elim (bits a j) (bits b j)) =
      Sum.elim (bits c j) (bits d j) := by
  let p : Fin (n+k) ≃ Fin n ⊕ Fin k := finSumFinEquiv.symm
  have col := column_run (pack a b) j [l,u,v,r]
  rw [funext h] at col
  funext w
  obtain ⟨i,rfl⟩ := p.surjective w
  change (run (Combine.relabel p L) (Combine.relabel p U) (Combine.relabel p V)
    (Combine.relabel p R) _ ∘ p) i = _
  rw [run, Combine.relabel_act, Combine.relabel_act, Combine.relabel_act,
    Combine.relabel_act, hr, hv, hu, hl]
  have eq (x : Mask (Fin n)) (y : Mask (Fin k)) :
      Sum.elim (bits x j) (bits y j) ∘ p = BorrowedExample.column (pack x y) j := by
    funext z
    change Sum.elim _ _ (p z) = (Sum.elim x y (p z)).testBit j
    cases p z <;> rfl
  rw [eq]
  exact (congrFun col.symm i).trans (congrFun (eq c d).symm i)

private theorem span (P : State (Fin m) → Prop) (zero : P (fun _ => false))
    (add : ∀ x y, P x → P y → P (addBits x y))
    (cols : ∀ j, P (bits basis j)) (s : State (Fin m)) : P s := by
  let part (t : Finset (Fin m)) : State (Fin m) := fun i => if i ∈ t then s i else false
  have all (t : Finset (Fin m)) : P (part t) := by
    induction t using Finset.induction_on with
    | empty => simpa [part] using zero
    | @insert i t hi ih =>
      cases h : s i with
      | false =>
        have e : part (insert i t) = part t := by
          funext j
          by_cases hj : j = i <;> simp [part,hj,h]
        exact e.symm ▸ ih
      | true =>
        have e : part (insert i t) = addBits (bits basis i.val) (part t) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [part,addBits,bits,basis,h,hi]
          simp [part,addBits,bits,basis,hj,Fin.val_inj]
        rw [e]
        exact add _ _ (cols _) ih
  simpa [part] using all Finset.univ

private abbrev left (k : Nat) (s : State (Fin n)) : State (Fin n ⊕ Fin k) :=
  Sum.elim s (fun _ => false)

private abbrev right (n : Nat) (s : State (Fin k)) : State (Fin n ⊕ Fin k) :=
  Sum.elim (fun _ => false) s

private theorem split_action (L U V R : Layer (Fin n ⊕ Fin k)) (matrix : Mask (Fin n))
    (data : ∀ j, run L U V R (left k (bits basis j)) = left k (bits matrix j))
    (borrow : ∀ j, run L U V R (right n (bits basis j)) = right n (bits basis j)) :
    ∃ F : State (Fin n) → State (Fin n),
      (∀ s, run L U V R (left k s) = left k (F s)) ∧
      ∀ s, run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr) := by
  let T := run L U V R
  have plus (x y) : T (addBits x y) = addBits (T x) (T y) := by
    simp only [T,run,Layer.act_addBits]
  have z : T (fun _ => false) = (fun _ => false) := by simp [T,run]
  have zl : left (n := n) k (fun _ => false) = (fun _ => false) := by
    funext w; cases w <;> rfl
  have zr : right (k := k) n (fun _ => false) = (fun _ => false) := by
    funext w; cases w <;> rfl
  have clean (s : State (Fin n)) : ∀ i, T (left k s) (.inr i) = false := by
    refine span (fun x => ∀ i, T (left k x) (.inr i) = false) ?_ ?_ ?_ s
    · rw [zl,z]; exact fun _ => rfl
    · intro x y hx hy i
      have e : left k (addBits x y) = addBits (left k x) (left k y) := by
        funext w; cases w <;> rfl
      rw [e,plus,addBits,hx,hy]; rfl
    · intro j i
      rw [show T _ = _ from data j]; rfl
  have fixed (s : State (Fin k)) : T (right n s) = right n s := by
    refine span (fun y => T (right n y) = right n y) ?_ ?_ borrow s
    · rw [zr,z]
    intro x y hx hy
    have e : right n (addBits x y) = addBits (right n x) (right n y) := by
      funext w; cases w <;> rfl
    rw [e,plus,hx,hy]
  let F := fun s => T (left k s) ∘ Sum.inl
  have act (s) : T (left k s) = left k (F s) := by
    funext w
    cases w with
    | inl => rfl
    | inr i => exact clean s i
  refine ⟨F,act,fun s => ?_⟩
  have e : s = addBits (left k (s ∘ Sum.inl)) (right n (s ∘ Sum.inr)) := by
    funext w; cases w <;> simp [left,right,addBits]
  change T s = _
  conv => lhs; rw [e,plus,act,fixed]
  funext w; cases w <;> simp [left,right,addBits]

private theorem coeff (j : Nat) (i : Fin n) :
    coordinate id j (pulse i) = bits basis j i := by
  rw [coordinate,bits,basis,Nat.testBit_two_pow]
  split
  · simp [pulse,Fin.ext_iff,eq_comm]
  · simp [show i.val ≠ j by omega]

private theorem model_of_columns (L U V R : Layer (Fin n ⊕ Fin k))
    (matrix inverseTranspose : Mask (Fin n))
    (distinct : ∀ i, matrix i ≠ basis i ∨ inverseTranspose i ≠ basis i)
    (F : State (Fin n) → State (Fin n))
    (act : ∀ s, run L U V R (left k s) = left k (F s))
    (data : ∀ j, run L U V R (left k (bits basis j)) = left k (bits matrix j))
    (dual : ∀ j, run L.dual U.dual V.dual R.dual (left k (bits basis j)) =
      left k (bits inverseTranspose j)) :
    Model F matrix inverseTranspose := by
  let unpack := fun s => run R V U L (left k s) ∘ Sum.inl
  have inv (s) : unpack (F s) = s := by
    unfold unpack
    rw [← act,undo]
    rfl
  have zero : F (fun _ => false) = (fun _ => false) := by
    have h := act (fun _ => false)
    rw [show left (n := n) k (fun _ => false) = (fun _ => false) by
          funext w; cases w <;> rfl, run, Layer.zero, Layer.zero, Layer.zero, Layer.zero] at h
    exact funext fun i => (congrFun h (.inl i)).symm
  have fwd (j) : bits matrix j = F (bits basis j) := by
    have h := (data j).symm.trans (act _)
    exact funext fun i => congrFun h (.inl i)
  have rev (j : Nat) (i : Fin n) :
      coordinate id j (unpack (pulse i)) = bits inverseTranspose j i := by
    let e : Fin n → Fin n ⊕ Fin k := Sum.inl
    have lin : LinearBit (coordinate e j) := by
      intro s t
      unfold coordinate
      split <;> rfl
    have seed : coordinate e j ∘ pulse = left k (bits basis j) := by
      funext w
      cases w with
      | inl a =>
        have pe : pulse (e a) ∘ e = pulse a := by funext b; simp [pulse,e]
        change coordinate id j (pulse (e a) ∘ e) = _
        rw [pe]
        exact coeff j a
      | inr a =>
        simp [coordinate,e,pulse,left]
    have h := run_dual_coeff L U V R lin
    rw [seed,dual] at h
    have pe : pulse (e i) = left k (pulse i) := by
      funext w; cases w <;> simp [pulse,e,left]
    have t := congrFun h.symm (e i)
    simp only [Function.comp_apply,pe] at t
    exact t
  refine ⟨zero,?_,fwd,unpack,inv,(congrArg unpack zero.symm).trans (inv _),rev⟩
  intro i row col
  rcases distinct i with ne | ne
  · apply ne
    apply Nat.eq_of_testBit_eq
    intro j
    exact (congrFun (fwd j) i).trans (row _)
  · apply ne
    apply Nat.eq_of_testBit_eq
    intro j
    have fixed : unpack (pulse i) = pulse i := (congrArg unpack col.symm).trans (inv _)
    exact (rev j i).symm.trans ((congrArg (coordinate id j) fixed).trans (coeff j i))

/-- A kernel-decidable certificate for four layers on `n` data and `k` borrowed wires. -/
theorem realize (matrix inverseTranspose : Mask (Fin n))
    (l u v r : BorrowedExample.Layer (n+k))
    (h : Checks (k := k) matrix inverseTranspose l u v r) :
    ∃ F, Model F matrix inverseTranspose ∧
      ∃ L U V R : Layer (Fin n ⊕ Fin k), ∀ s,
        run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr) := by
  obtain ⟨ml,mu,mv,mr,data,borrow,dual,distinct⟩ := h
  obtain ⟨L,fl,dl⟩ := both l ml
  obtain ⟨U,fu,du⟩ := both u mu
  obtain ⟨V,fv,dv⟩ := both v mv
  obtain ⟨R,fr,dr⟩ := both r mr
  let move := Combine.relabel (finSumFinEquiv (m := n) (n := k)).symm
  have z (m j : Nat) : bits (fun _ : Fin m => 0) j = (fun _ => false) := by
    funext i; simp [bits]
  have f := transfer l u v r L U V R fl fu fv fr basis matrix
    (fun _ : Fin k => 0) (fun _ => 0) data
  have b := transfer l u v r L U V R fl fu fv fr (fun _ : Fin n => 0)
    (fun _ => 0) (basis (n := k)) basis borrow
  have d := transfer _ _ _ _ L.dual U.dual V.dual R.dual dl du dv dr
    basis inverseTranspose (fun _ : Fin k => 0) (fun _ => 0) dual
  simp only [z] at f b d
  obtain ⟨F,act,all⟩ := split_action (move L) (move U) (move V) (move R) matrix f b
  exact ⟨F,model_of_columns _ _ _ _ matrix inverseTranspose distinct F act f d,
    move L,move U,move V,move R,all⟩

end Q1Grover.Borrowed.Table
