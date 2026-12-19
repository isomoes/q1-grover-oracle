import Q1Grover.BorrowedProbeBlock
import Q1Grover.BorrowedPaddingCost

namespace Q1Grover.Borrowed.Table
open BorrowedExample (Matching as_relation stepBit column column_run step)
open Combine (relabel relabel_act relabel_cost)
open Cut (bits)

variable {n k : Nat}

private theorem countedLayer (a : BorrowedExample.Layer n) (ha : Matching a) :
    ∃ A : Layer (Fin n), (∀ s, A.act s = stepBit s a) ∧ A.cost ≤ a.length := by
  obtain ⟨A,gates,act⟩ := as_relation a ha
  have eq : A.edges = a.toFinset := by
    ext ⟨i,j⟩
    simp [gates]
  exact ⟨A,act,by rw [Layer.cost,eq]; exact List.toFinset_card_le _⟩

private theorem run_ext {W : Type} [Fintype W] (A B C D L U V R : Layer W)
    (cols : ∀ i, run A B C D (pulse i) = run L U V R (pulse i)) :
    run A B C D = run L U V R := by
  classical
  funext s
  let x (t : Finset W) : State W := fun i => if i ∈ t then s i else false
  have eq (t : Finset W) : run A B C D (x t) = run L U V R (x t) := by
    induction t using Finset.induction_on with
    | empty => simp [x,run]
    | @insert i t hi ih =>
      cases h : s i with
      | false =>
        have e : x (insert i t) = x t := by
          funext j
          by_cases hj : j = i <;> simp [x,hj,h]
        rw [e,ih]
      | true =>
        have e : x (insert i t) = addBits (pulse i) (x t) := by
          funext j
          by_cases hj : j = i <;> simp [x,hj,h,hi,addBits,pulse]
        rw [e]
        simp only [run,Layer.act_addBits] at cols ih ⊢
        rw [cols,ih]
  simpa [x] using eq Finset.univ

/-- The listed gates suffice for the same action certified by `realize`,
without any uniqueness hypothesis on the outer layers. -/
theorem realize_cost (m d : Fin n → Nat) (l u v r : BorrowedExample.Layer (n+k))
    (test : Checks (k := k) m d l u v r) :
    ∃ F, Model F m d ∧ Ambient.FourCost F k (l.length + u.length + v.length + r.length) := by
  obtain ⟨F,model,L,U,V,R,upper⟩ := realize m d l u v r test
  obtain ⟨ml,mu,mv,mr,data,borrow,_⟩ := test
  obtain ⟨A,fa,ca⟩ := countedLayer l ml.1
  obtain ⟨B,fb,cb⟩ := countedLayer u mu.1
  obtain ⟨C,fc,cc⟩ := countedLayer v mv.1
  obtain ⟨D,fd,cd⟩ := countedLayer r mr.1
  let p : Fin (n+k) ≃ Fin n ⊕ Fin k := finSumFinEquiv.symm
  let T := run (relabel p A) (relabel p B) (relabel p C) (relabel p D)
  refine ⟨F,model,relabel p A,relabel p B,relabel p C,relabel p D,?_,by
    simp only [relabel_cost]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ca cb) cc) cd⟩
  have col (a c : Fin n → Nat) (b e : Fin k → Nat)
      (h : ∀ i, [l,u,v,r].foldl step (Sum.elim a b ∘ p) i = (Sum.elim c e ∘ p) i)
      (j : Nat) :
      T (Sum.elim (bits a j) (bits b j)) = Sum.elim (bits c j) (bits e j) := by
    have eq (x : Fin n → Nat) (y : Fin k → Nat) :
        Sum.elim (bits x j) (bits y j) ∘ p = column (Sum.elim x y ∘ p) j := by
      funext z
      simp only [Function.comp_apply,column]
      cases p z <;> rfl
    have act := column_run (Sum.elim a b ∘ p) j [l,u,v,r]
    rw [funext h] at act
    funext w
    obtain ⟨i,rfl⟩ := p.surjective w
    change (T _ ∘ p) i = (Sum.elim _ _ ∘ p) i
    unfold T
    rw [run,relabel_act,relabel_act,relabel_act,relabel_act,fd,fc,fb,fa,eq,eq]
    exact congrFun act.symm i
  have same : T = run L U V R := by
    apply run_ext
    have seed {a : Nat} (i : Fin a) : bits basis i.val = pulse i := by
      funext j
      simp [bits,basis,pulse,Nat.testBit_two_pow,Fin.val_inj,eq_comm]
    have z (a j : Nat) : bits (fun _ : Fin a => 0) j = (fun _ => false) := by
      funext i; simp [bits]
    rintro (i|i)
    · have h := col basis m (fun _ => 0) (fun _ => 0) data i.val
      rw [model.matrix_bits,seed,z] at h
      rw [upper,show pulse (Sum.inl i : Fin n ⊕ Fin k) =
        Sum.elim (pulse i) (fun _ => false) by funext w; cases w <;> simp [pulse]]
      exact h
    · have h := col (fun _ => 0) (fun _ => 0) basis basis borrow i.val
      rw [seed,z] at h
      rw [upper,show pulse (Sum.inr i : Fin n ⊕ Fin k) =
        Sum.elim (fun _ => false) (pulse i) by funext w; cases w <;> simp [pulse]]
      simpa [Function.comp_def,model.zero] using h
  exact fun s => (congrFun same s).trans (upper s)

end Q1Grover.Borrowed.Table

namespace Q1Grover.Borrowed.Probe.Certificate
variable {n k : Nat} {m d : Fin n → Nat}

theorem costBlock (cert : Certificate (finish m d) k) (h : cert.Verified)
    (l u v r : BorrowedExample.Layer (n+k)) (test : Table.Checks (k := k) m d l u v r) :
    Combine.CostBlock n k (l.length + u.length + v.length + r.length) := by
  obtain ⟨F,model,cost⟩ := Table.realize_cost m d l u v r test
  exact ⟨Fin n,inferInstance,F,Fintype.card_fin n,cert.hard model cost.four h,cost⟩

end Q1Grover.Borrowed.Probe.Certificate
