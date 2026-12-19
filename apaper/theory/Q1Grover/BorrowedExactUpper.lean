import Q1Grover.BorrowedSix
import Q1Grover.BorrowedResidue
import Q1Grover.BorrowedWorst

/-! Upper bound on the number of borrowed wires required by a
four-layer action, valid in every fixed finite ambient space. -/
namespace Q1Grover.Borrowed
open Layer Width Combine

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R : Layer W}

theorem DataFour.width_zero (h : DataFour D (run L U V R)) : kStar D L U V R = 0 := by
  classical
  obtain ⟨P,Q,S,T,p,q,s,t,eq⟩ := h
  have nil : usedBorrowed D P Q S T = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i mem
    obtain ⟨_,outside,active⟩ := Finset.mem_filter.mp mem
    have idle {M : Layer W} (only : Only D M) : M.Idle i :=
      ⟨fun ⟨_,g⟩ => outside (only g).1,fun ⟨_,g⟩ => outside (only g).2⟩
    exact active ⟨idle p,idle q,idle s,idle t⟩
  have bound := kStar_le D eq
  rw [nil,Finset.card_empty] at bound
  exact Nat.eq_zero_of_le_zero bound

theorem kStar_upper (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    kStar D L U V R ≤ worst (dataCount D) := by
  by_cases small : dataCount D ≤ 4
  · rw [(four_small f g small).width_zero]
    exact Nat.zero_le _
  unfold worst
  split
  · rename_i special
    rcases special with tiny|six|residue
    · omega
    · obtain ⟨_,_,_,_,_,_,h,m,_,_,le⟩ := best_form f g
      exact (le.trans (m.six h six)).trans (by omega)
    have bound := residue_bound (r := dataCount D / 3) f g (by omega) (by omega)
    omega
  obtain ⟨_,_,_,_,eq,bound,_⟩ := four_width f g
  exact (kStar_le D eq).trans (le_trans bound (min_le_right _ _))

end Q1Grover.Borrowed
