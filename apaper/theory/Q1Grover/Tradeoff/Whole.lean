import Q1Grover.BorrowedTableCost
import Q1Grover.BorrowedPairFilter

/-! Use *all* positions, including the identity register, at the middle
cut. No path through an unobserved wire is possible. -/
namespace Q1Grover.Borrowed.Tradeoff
open Probe
open Cut (Mask bits push propagate midpoint mask_ext bits_push)
open Table (basis)
open Ambient
variable {n b g : Nat} {F G : State (Fin n) → State (Fin n)}
  {m d : Mask (Fin n)}

def pad (b : Nat) (m : Mask (Fin n)) : Mask (Fin n ⊕ Fin b) :=
  Sum.elim m (fun j => 2 ^ (n + j.val))

private theorem data_linear (h : Four F b) (x y : State (Fin n)) :
    F (addBits x y) = addBits (F x) (F y) := by
  obtain ⟨L,U,V,R,act⟩ := h
  let lift (s : State (Fin n)) := Sum.elim s (fun _ : Fin b => false)
  have eq : run L U V R (lift (addBits x y)) =
      addBits (run L U V R (lift x)) (run L U V R (lift y)) := by
    rw [show lift (addBits x y) = addBits (lift x) (lift y) by
      funext i; cases i <;> rfl]
    simp only [run,Layer.act_addBits]
  rw [act,act,act] at eq
  exact funext fun i => congrFun eq (.inl i)

theorem same_matrix {c : Nat} (hf : Table.Model F m d) (hg : Table.Model G m d)
    (f : Four F b) (q : Four G c) : F = G := by
  funext s
  let slice (A : Finset (Fin n)) : State (Fin n) := fun i => if i ∈ A then s i else false
  have eq (A : Finset (Fin n)) : F (slice A) = G (slice A) := by
    induction A using Finset.induction_on with
    | empty => simp [slice,hf.zero,hg.zero]
    | @insert i A hi ih =>
      cases h : s i
      · have step : slice (insert i A) = slice A := by
          funext j; by_cases t : j = i <;> simp [slice,t,h]
        rw [step,ih]
      have step : slice (insert i A) = addBits (bits basis i.val) (slice A) := by
        funext j
        by_cases t : j = i
        · subst j; simp [slice,addBits,bits,basis,h,hi]
        simp [slice,addBits,bits,basis,t,Fin.val_inj]
      rw [step,data_linear f,data_linear q,← hf.matrix_bits,← hg.matrix_bits,ih]
  simpa [slice] using eq Finset.univ

variable {L U V R : Layer (Fin n ⊕ Fin b)}

private theorem basis_extension (model : Table.Model F m d)
    (act : ∀ s, run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)) :
    propagate L U V R (pad b basis) = pad b m ∧
      propagate L.dual U.dual V.dual R.dual (pad b basis) = pad b d := by
  have columns (A B C D : Layer (Fin n ⊕ Fin b)) (a : Mask (Fin n ⊕ Fin b)) (k) :
      bits (propagate A B C D a) k = run A B C D (bits a k) := by
    simp only [propagate,bits_push,run]
  constructor
  · apply mask_ext
    intro k
    rw [columns,act]
    funext i
    cases i with
    | inl j => exact congrFun (model.matrix_bits k).symm j
    | inr => rfl
  let a : Mask (Fin n ⊕ Fin b) := Sum.elim basis (fun _ => 0)
  have zero : ZeroOutside Sum.inl a := by
    rintro (i|j) h
    · exact (h ⟨i,rfl⟩).elim
    rfl
  have on (s) : run L U V R s ∘ Sum.inl = F (s ∘ Sum.inl) := by rw [act]; rfl
  have pres (s) (h : Clean (inside Sum.inl) s) : Clean (inside Sum.inl) (run L U V R s) := by
    rw [act]
    rintro (i|j) out
    · exact (out ⟨i,rfl⟩).elim
    exact h _ out
  obtain ⟨_,_,out,val⟩ := output_masks model Sum.inl_injective on pres zero rfl
  have dual : propagate L.dual U.dual V.dual R.dual a = Sum.elim d (fun _ => 0) := by
    funext i
    cases i with
    | inl j => exact congrFun val j
    | inr j => exact out _ (fun ⟨_,bad⟩ => nomatch bad)
  apply mask_ext
  intro k
  let extra (s : State (Fin n ⊕ Fin b)) :=
    if h : ∃ j : Fin b, n + j.val = k then s (.inr (Classical.choose h)) else false
  have lin : LinearBit extra := by intro x y; unfold extra; split <;> rfl
  have fixed (s) : extra (run R V U L s) = extra s := by
    have h := act (run R V U L s)
    rw [undo] at h
    unfold extra
    split
    · rename_i hit
      exact (congrFun h (.inr (Classical.choose hit))).symm
    rfl
  have orig (x : Mask (Fin n)) :
      bits (pad b x) k = addBits (bits (Sum.elim x (fun _ : Fin b => 0)) k) (extra ∘ pulse) := by
    funext i
    cases i with
    | inl j =>
      simp only [bits,pad,addBits,Function.comp_apply,Sum.elim_inl,extra]
      split <;> simp [pulse]
    | inr j =>
      simp only [bits,pad,addBits,Function.comp_apply,Sum.elim_inr,extra,Nat.testBit_two_pow]
      split
      · rename_i hit
        have choice := Classical.choose_spec hit
        simp [pulse,Fin.ext_iff]
        omega
      rename_i none
      have ne : n + j.val ≠ k := fun h => none ⟨j,h⟩
      simp [ne]
  rw [columns,orig,orig]
  have fix := run_dual_coeff L U V R lin
  rw [show extra ∘ run R V U L = extra from funext fixed] at fix
  have step := columns L.dual U.dual V.dual R.dual a k
  rw [dual] at step
  change run _ _ _ _ (addBits (bits a k) _) = _
  simp only [run,Layer.act_addBits] at step fix ⊢
  rw [← step,fix]

/-- In the signed outer profiles, free means idle because `e` is onto. -/
theorem whole (model : Table.Model F m d)
    (act : ∀ s, run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr))
    {N : Nat} (e : Fin N ≃ (Fin n ⊕ Fin b)) (endRows : Board N)
    (seed : ∀ i, pad b (basis (n := n)) (e i) = 2 ^ i.val)
    (last : ∀ i, endRows i = (pad b m (e i),pad b d (e i))) :
    Observation endRows e L U V R := by
  let a := pad b (basis (n := n))
  have empty (x) : ZeroOutside e x := fun w no => (no (e.surjective w)).elim
  obtain ⟨p,q⟩ := basis_extension model act
  have h : start = view e a a := funext fun i => Prod.ext (seed i).symm (seed i).symm
  have t : endRows = view e (propagate L U V R a)
      (propagate L.dual U.dual V.dual R.dual a) := by
    unfold a
    rw [p,q]
    exact funext last
  obtain ⟨l,hl⟩ := describe e.injective L
  obtain ⟨r,hr⟩ := describe e.injective R
  refine ⟨l,r,view e (push U (push L a)) (push U.dual (push L.dual a)),hl,hr,?_,?_⟩
  · rw [h,hl.rows (empty _) (empty _)]
    exact path_two L U (empty _) (empty _)
  rw [t,hr.rows (empty _) (empty _)]
  intro j
  simpa only [midpoint] using path_two R V (empty (propagate L U V R a))
    (empty (propagate L.dual U.dual V.dual R.dual a)) j

end Q1Grover.Borrowed.Tradeoff
