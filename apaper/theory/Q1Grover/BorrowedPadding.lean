import Q1Grover.BorrowedPaddingCost

/-! Pad a composable block by nontrivial two- and three-wire chains.
For a gap of at least two, exactly one chain of length two is used if
the gap is odd; all remaining gates are disjoint single CNOTs. -/
namespace Q1Grover.Borrowed
open Ambient Combine
open BorrowedExample (Matching as_relation stepBit)

variable {n m k g : Nat}

private theorem counted (a : BorrowedExample.Layer n) (ha : Matching a) :
    ∃ A : Layer (Fin n), (∀ s, A.act s = stepBit s a) ∧ A.cost ≤ a.length := by
  obtain ⟨A,gates,act⟩ := as_relation a ha
  have eq : A.edges = a.toFinset := by
    ext ⟨i,j⟩
    simp [gates]
  exact ⟨A,act,by rw [Layer.cost,eq]; exact List.toFinset_card_le _⟩

/-- A pulse at the head reaches every site. It changes the head's column
and every other site's row, ruling out any independent identity wire. -/
private theorem chain (a b : BorrowedExample.Layer n) (ha : Matching a) (hb : Matching b)
    (x y : Fin n) (ne : x ≠ y)
    (hit : ∀ i, stepBit (stepBit (fun j => decide (j = x)) a) b i = true) :
    CostBlock n 0 (a.length + b.length) := by
  obtain ⟨A,fa,ca⟩ := counted a ha
  obtain ⟨B,fb,cb⟩ := counted b hb
  let F := fun s => B.act (A.act s)
  have all (i) : F (pulse x) i = true := by
    rw [show pulse x = fun j => decide (j = x) by funext j; simp [pulse]]
    unfold F
    rw [fb,fa]
    exact hit i
  have cost : FourCost F 0 (a.length + b.length) := by
    let E : Layer (Fin 0) := .empty
    refine ⟨parallel A E,parallel B E,.empty,.empty,fun s => ?_,?_⟩
    · simp only [run,Layer.empty_act]
      funext w
      cases w with
      | inl i =>
        change ((parallel B E).act _ ∘ Sum.inl) i = _
        rw [parallel_left,parallel_left]
        rfl
      | inr i => exact Fin.elim0 i
    have left := parallel_cost_le A E
    have right := parallel_cost_le B E
    have z : E.cost = 0 := by simp [E,Layer.cost,Layer.edges,Layer.empty]
    have w : (Layer.empty : Layer (Fin n ⊕ Fin 0)).cost = 0 := by
      simp [Layer.cost,Layer.edges,Layer.empty]
    omega
  refine ⟨Fin n,inferInstance,F,Fintype.card_fin _,⟨by simp [F],?_,cost.four,?_⟩,cost⟩
  · intro i row col
    by_cases eq : x = i
    · subst i
      exact Bool.false_ne_true ((pulse_ne ne).symm.trans ((congrFun col y).symm.trans (all y)))
    exact Bool.false_ne_true ((pulse_ne eq).symm.trans ((row _).symm.trans (all i)))
  intro W e L U V R _ _ _
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

namespace Combine.CostBlock

theorem pad_two (a : CostBlock n k g) : CostBlock (n+2) k (g+1) :=
  a.add (chain (n := 2) [(0,1)] [] (by decide) (by decide) 0 1
    (by decide) (by decide +kernel))

theorem pad_three (a : CostBlock n k g) : CostBlock (n+3) k (g+2) :=
  a.add (chain (n := 3) [(0,1)] [(1,2)] (by decide) (by decide) 0 1
    (by decide) (by decide +kernel))

theorem pad (a : CostBlock n k g) (width : n+2 ≤ m) :
    CostBlock m k (g + (m-n+1)/2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m ≤ n+3
    · rcases (show m = n+2 ∨ m = n+3 by omega) with rfl|rfl
      · rw [show (n+2-n+1)/2 = 1 by omega]
        exact a.pad_two
      rw [show (n+3-n+1)/2 = 2 by omega]
      exact a.pad_three
    have ext := (ih (m-2) (by omega) (by omega)).pad_two
    rwa [show m-2+2 = m by omega,
      show g + (m-2-n+1)/2 + 1 = g + (m-n+1)/2 by omega] at ext

end Combine.CostBlock

theorem padded_family {n k : Nat} (big : 3 ≤ k) (le : k ≤ Combine.worst n) :
    ∃ F : State (Fin n) → State (Fin n), (∀ b, Ambient.Four F b ↔ k ≤ b) ∧
      Ambient.FourCost F k ((n + 13*k + 1)/2) := by
  have base := (block_triple Profile9.block Profile12.block Profile15.block k big).with_capacity
  unfold worst at le
  rcases (show n = 3*k ∨ 3*k+2 ≤ n by split at le <;> omega) with rfl|gap
  · rw [show (3*k + 13*k + 1)/2 = 2*(3*k+k) by omega]
    exact base.family
  rw [show (n + 13*k + 1)/2 = 2*(3*k+k) + (n-3*k+1)/2 by omega]
  exact (base.pad gap).family

end Q1Grover.Borrowed
