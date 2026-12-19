import Q1Grover.PathCXFrontier

/-! Interface and optimality examples for `path-cx.md`. -/

namespace Q1Grover.PathCX.Examples

open Layout

private def pair (a b : Relay) : Layout :=
  ⟨3, by decide, fun i => if i = 1 then a else b⟩

example : (pair .zero .plus).word (.edge 1) = [0,2,1,0,2] := by decide
example : (pair .plus .zero).word (.edge 0) = [1,2,1,0,1,2,1] := by decide

-- A clean relay word restores a borrowed label but corrupts the data.
example : ¬(Layout.mk 2 (by decide) (fun _ => .borrowed)).Correct [0,1,0] := by
  intro h
  have test := h.target (fun i => decide (i = 1)) (by
    constructor
    · intro i hi
      change 2 < i at hi
      simp; omega
    · simp)
  exact (by decide : ¬(true = false)) test

private def ppzz : Layout :=
  ⟨5, by decide, fun i => if i ≤ 2 then .plus else .zero⟩

example {w : List ℕ} (h : ppzz.Correct w) : 4 ≤ w.count 1 ∨ 4 ≤ w.count 3 :=
  ((h.cutBounds (budget := w.count) (fun _ _ => le_rfl)) 3 (by decide)).2 1 (by decide)

-- A borrowed gap in ZDP: its single representative is the middle vertex.
private def zdp : Layout :=
  ⟨4, by decide, fun i => if i = 1 then .zero else if i = 2 then .borrowed else .plus⟩

example : zdp.Pareto (zdp.word (.vertex 2)) := by
  have gap : zdp.Gap 1 2 := by
    rw [gap_iff]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro i lo hi
    have : i = 2 := by omega
    subst i
    decide
  exact gap.pareto

-- Every allowed center is included, not just the two minimizing edges.
private theorem ppzz_bound (c : Center) (hc : ppzz.Allowed c) :
    13 ≤ (ppzz.word c).length := by
  cases c with
  | vertex k =>
    have h : 0 < k ∧ k < 5 := hc
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  | edge j =>
    have h : j < 5 := hc.1
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem ppzz_optimal :
    ppzz.Correct (ppzz.word (.edge 0)) ∧ (ppzz.word (.edge 0)).length = 13 ∧
    ∀ w, ppzz.Correct w → 13 ≤ w.length := by
  refine ⟨word_correct (by simp [Allowed, ppzz, a, b]), by decide, ?_⟩
  intro w hw
  obtain ⟨c, hc, _, hle, _⟩ := hw.center_le
  exact (ppzz_bound c hc).trans hle

end Q1Grover.PathCX.Examples

/-- info: 'Q1Grover.PathCX.Examples.ppzz_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Examples.ppzz_optimal
