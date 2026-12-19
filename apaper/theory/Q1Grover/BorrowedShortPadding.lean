import Q1Grover.BorrowedPadding

/-! Matching capacity and padding for the one-relay threshold.
The six-wire witness leaves one endpoint empty per layer. -/
namespace Q1Grover.Borrowed
open Ambient Combine Width

variable {n k : Nat}

theorem Combine.Block.matching_capacity (a : Block n k) :
    CostBlock n k (4*((n+k)/2)) := by
  obtain ⟨I,fi,F,size,f⟩ := a
  obtain ⟨L,U,V,R,act⟩ := f.upper
  have bound (M : Layer (I ⊕ Fin k)) : M.cost ≤ (n+k)/2 := by
    have le := Finset.card_le_univ (busy M)
    rw [busy_card,Fintype.card_sum,Fintype.card_fin,size] at le
    omega
  exact ⟨I,fi,F,size,f,L,U,V,R,act,by
    have := bound L
    have := bound U
    have := bound V
    have := bound R
    omega⟩

theorem one_family_upper (le : 1 ≤ worst n) : CostBlock n 1 ((n+19)/2) := by
  have large : 5 ≤ n := by unfold worst at le; split at le <;> omega
  have a : CostBlock 5 1 12 := Profile5.block.matching_capacity
  have b : CostBlock 6 1 12 := Profile6.block.matching_capacity
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n by omega) with rfl|rfl|rfl|gap
  · exact a
  · exact b
  · exact a.pad_two
  have h := b.pad gap
  rwa [show 12 + (n-6+1)/2 = (n+19)/2 by omega] at h

end Q1Grover.Borrowed
