import Q1Grover.BorrowedCap

/-! A target-specific separation of the minimum workspace at two gate
budgets. A witness has a four-layer solution at the narrower width; that
solution necessarily exceeds the stated gate cap. -/
namespace Q1Grover.Borrowed.Tradeoff
open Ambient Combine

variable {n b k g : Nat} {F : State (Fin n) → State (Fin n)}

def Gap (F : State (Fin n) → State (Fin n)) (g : Nat) :=
  ∃ a b, Four F a ∧ FourCost F b g ∧ ¬FourCost F a g

def Step (F : State (Fin n) → State (Fin n)) (k g : Nat) :=
  0 < k ∧ Four F (k-1) ∧ FourCost F k g ∧ ¬FourCost F (k-1) g

theorem gap_iff : Gap F g ↔ ∃ k, Step F k g := by
  constructor
  · rintro ⟨a,b,f,c,no⟩
    obtain ⟨k,h,low,_⟩ := c.cap_minimum
    have lt : a < k := Nat.lt_of_not_ge fun le => no (h.mono le)
    exact ⟨k,by omega,f.mono (by omega),h,fun x => by have := low _ x; omega⟩
  rintro ⟨k,_,f,h,no⟩
  exact ⟨_,_,f,h,no⟩

theorem capacity (h : Four F b) : FourCost F b (4 * ((n+b)/2)) := by
  obtain ⟨L,U,V,R,act⟩ := h
  have cap (A : Layer (Fin n ⊕ Fin b)) : 2 * A.cost ≤ n+b := by
    have bound := Finset.card_le_univ (Width.busy A)
    rwa [Width.busy_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at bound
  have := cap L
  have := cap U
  have := cap V
  have := cap R
  exact ⟨L,U,V,R,act,by omega⟩

theorem necessary (h : Step F k g) :
    0 < k ∧ k ≤ worst n ∧ n + overhead k ≤ 2*g ∧ g < 4 * ((n+k-1)/2) := by
  obtain ⟨pos,f,c,no⟩ := h
  have need (j) (p : FourCost F j g) : k ≤ j :=
    Nat.le_of_not_gt fun lt => no (p.mono (by omega))
  have bounds := c.cap_lower pos need
  exact ⟨pos,bounds.2.1,bounds.2.2,Nat.lt_of_not_ge fun le =>
    no ((capacity f).weaken (by omega))⟩

theorem small (h : Gap F g) : 8 ≤ n := by
  obtain ⟨k,h⟩ := gap_iff.mp h
  have t := necessary h
  unfold worst overhead at t
  split_ifs at t <;> omega

theorem eight {F : State (Fin 8) → State (Fin 8)} (h : Gap F g) :
    Step F 1 g ∧ 13 ≤ g ∧ g ≤ 15 := by
  obtain ⟨k,p⟩ := gap_iff.mp h
  have t := necessary p
  rw [show worst 8 = 2 by decide] at t
  have one : k = 1 := by
    unfold overhead at t
    split_ifs at t <;> omega
  subst k
  rw [show overhead 1 = 18 by decide] at t
  exact ⟨p,by omega,by omega⟩

/-- In particular the cap and the uncapped problem have exactly the same
least width through seven data positions, for every feasible cap. -/
theorem stable (le : n ≤ 7) {a : Nat} (u : Four F a) (t : FourCost F b g) :
    FourCost F a g := by
  by_contra no
  have := small (F := F) (g := g) ⟨a,b,u,t,no⟩
  omega

end Q1Grover.Borrowed.Tradeoff
