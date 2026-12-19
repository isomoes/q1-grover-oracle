import Q1Grover.Minimum.Join
import Q1Grover.Minimum.Symmetry

/-! Link the five-layer test to the all-input realization contract.
Column propagation uses the same matching sequence in the two directions. -/
namespace Q1Grover.Borrowed.Minimum
open Probe
open Cut (Mask push bits bits_push mask_ext)
open Table (basis)

variable {n b : Nat} {w : Word n} {L U E V R : Layer (Fin n ⊕ Fin b)}

private def pad (x : Mask (Fin n)) : Mask (Fin n ⊕ Fin b) :=
  Sum.elim x (fun _ => 0)

private theorem outside (x : Mask (Fin n)) :
    ZeroOutside Sum.inl (pad (b := b) x) := by
  rintro (i|j) hw
  · exact (hw ⟨i,rfl⟩).elim
  rfl

private theorem center (h : ∀ s, R.act (V.act (E.act (U.act (L.act s)))) =
    Sum.elim (eval w (s ∘ Sum.inl)) (s ∘ Sum.inr)) :
    push E (push U (push L (pad basis))) =
      push V (push R (pad (w.foldl BorrowedExample.step basis))) := by
  have eq : push R (push V (push E (push U (push L (pad basis))))) =
      pad (w.foldl BorrowedExample.step basis) := by
    apply mask_ext
    intro k
    simp only [bits_push,h]
    funext i
    cases i with
    | inl j => exact congrFun (BorrowedExample.column_run basis k w).symm j
    | inr => rfl
  rw [← eq]
  apply mask_ext
  intro k
  simp only [bits_push,Layer.inv]

theorem no_five (hw : Legal w) (test : check (output w) = true) (b : Nat) :
    ¬ Ambient.Five (eval w) b := by
  rintro ⟨L,U,E,V,R,act⟩
  obtain ⟨l,p,left⟩ := project Sum.inl_injective L U (outside basis) (outside basis)
  obtain ⟨r,q,right⟩ := project Sum.inl_injective R V
    (outside (w.foldl BorrowedExample.step basis))
    (outside ((flipWord w).foldl BorrowedExample.step basis))
  exact blocked test left right (center act) (center (dual_act hw act))

end Q1Grover.Borrowed.Minimum
