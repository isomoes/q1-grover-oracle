import Q1Grover.Projection.Deadline
import Q1Grover.Projection.Bases
import Q1Grover.Tradeoff.First

/-! The first four-layer savings can be witnessed by an explicit family
whose gate optima are known for every later deadline, even for arbitrary
direct powers and arbitrary additional identity wires. -/
namespace Q1Grover.Borrowed.Projection
open Tradeoff Ambient DirectSum Combine
noncomputable section

def single : Layer (Fin 2) where
  gate i j := i = 0 ∧ j = 1
  out_eq h g := h.2.trans g.2.symm
  in_eq h g := h.1.trans g.1.symm
  separate h g := (by decide : (1 : Fin 2) ≠ 0) (h.2.symm.trans g.1)

private theorem single_hit : single.act (pulse 0) 1 = true := by
  rw [Layer.hit (show single.gate 0 1 from ⟨rfl,rfl⟩),
    pulse_ne (by decide : (0 : Fin 2) ≠ 1),pulse_self]
  rfl

private theorem single_core : Core single.act := by
  intro i h
  have miss : pulse (0 : Fin 2) 1 = false := pulse_ne (by decide)
  fin_cases i
  · exact Bool.false_ne_true (miss.symm.trans ((congrFun h.2 1).symm.trans single_hit))
  exact Bool.false_ne_true (miss.symm.trans ((h.1 (pulse 0)).symm.trans single_hit))

private theorem single_cost : FourCost single.act 0 1 := by
  let E := Layer.empty (W := Fin 0)
  refine ⟨parallel single E,.empty,.empty,.empty,fun s => ?_,?_⟩
  · simp only [run,Layer.empty_act]
    funext w
    cases w with
    | inl i => exact congrFun (parallel_left single E s) i
    | inr i => exact Fin.elim0 i
  have edges : single.edges = {(0,1)} := by
    ext ⟨i,j⟩
    simp [single]
  have one : single.cost = 1 := by rw [Layer.cost,edges,Finset.card_singleton]
  have z {W : Type} [Fintype W] : (Layer.empty (W := W)).cost = 0 := by
    simp [Layer.cost,Layer.edges,Layer.empty]
  simp only [z,Nat.add_zero]
  exact (parallel_cost_le single E).trans (by rw [one,show E.cost = 0 from z])

theorem single_bound : Bound single.act 1 := by
  let a : Fin 1 → Fin 2 := fun _ => 0
  refine ⟨single.act,single.inv,single.zero,Fin 1,Fin 0,inferInstance,inferInstance,
    blank _,a,Fin.elim0,?_,by simp⟩
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  intro i e
  have miss : pulse (0 : Fin 2) 1 = false := pulse_ne (by decide)
  exact Bool.false_ne_true (miss.symm.trans ((congrFun e 1).trans single_hit))

variable {n c : Nat} {F : State (Fin n) → State (Fin n)}

def adjoin (F : State (Fin n) → State (Fin n)) (s : State (Fin (n+2))) :=
  tensor F single.act (s ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm

theorem pad (h : Curve F c) (p : Bound F (c-3)) :
    Curve (adjoin F) (c+1) ∧ Bound (adjoin F) (c+1-3) := by
  let e : Fin n ⊕ Fin 2 ≃ Fin (n+2) := finSumFinEquiv
  have eq (s) : adjoin F s ∘ e = tensor F single.act (s ∘ e) :=
    funext fun i => by simp [adjoin,e]
  have low := h.gap.lower
  rw [show c+1-3 = c-3+1 by omega]
  exact ⟨h.adjoin single_core single_cost 0 single.zero e eq,
    (p.add single_bound).rename e eq⟩

theorem family (hn : 8 ≤ n) : ∃ F : State (Fin n) → State (Fin n),
    Curve F (firstCost n) ∧ Bound F (firstCost n - 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n ≤ 9
    · rcases (show n = 8 ∨ n = 9 by omega) with rfl|rfl
      · obtain ⟨F,m,h⟩ := Boundary8.curve
        exact ⟨F,h,eight m⟩
      obtain ⟨F,m,h⟩ := Boundary9.curve
      exact ⟨F,h,nine m⟩
    obtain ⟨F,h,p⟩ := ih (n-2) (by omega) (by omega)
    have sol : ∃ H : State (Fin (n-2+2)) → State (Fin (n-2+2)),
        Curve H (firstCost (n-2)+1) ∧ Bound H (firstCost (n-2)+1-3) :=
      ⟨adjoin F,pad h p⟩
    rwa [show n-2+2 = n by omega,show firstCost (n-2)+1 = firstCost n by
      unfold firstCost; omega] at sol

/-- At the first possible four-layer budget for a strict saving, the same
action admits a closed formula for all three resources at every scale. -/
theorem sharp (hn : 8 ≤ n) : ∃ F : State (Fin n) → State (Fin n),
    Gap F (firstCost n) ∧
    ∀ k b d g, Feasible (copies k F) b d g ↔
      k = 0 ∨ (d = 4 ∧ k*(firstCost n+1) - min k b ≤ g) ∨
        (5 ≤ d ∧ k*(firstCost n-3) ≤ g) := by
  obtain ⟨F,h,p⟩ := family hn
  exact ⟨F,h.gap,full_curve h p⟩

end
end Q1Grover.Borrowed.Projection
