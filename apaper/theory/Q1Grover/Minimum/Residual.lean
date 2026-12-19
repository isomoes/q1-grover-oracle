import Q1Grover.Minimum.Obstruction
import Q1Grover.Minimum.Cycle
import Q1Grover.Minimum.Case1
import Q1Grover.Minimum.Case2
import Q1Grover.Minimum.Case3
import Q1Grover.Minimum.Case4
import Q1Grover.Minimum.Case5
import Q1Grover.Minimum.Case6
import Q1Grover.Minimum.Case7
import Q1Grover.Minimum.Case8

/-! All symmetry images of the nine residual words have depth six,
even with arbitrarily many exactly restored workspace wires. -/
namespace Q1Grover.Borrowed.Minimum
variable {n : Nat} {w : Word n}

theorem residual_shape (hn : n ≤ 4) (m : w ∈ exceptions n) : Legal w ∧ w.length = 6 := by
  suffices ∀ u ∈ exceptions n, (∀ l ∈ u, BorrowedExample.Matching l) ∧ u.length = 6 from
    this w m
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with
    rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem residual_check (hn : n ≤ 4) (m : w ∈ exceptions n) :
    check (output w) = true := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with
    rfl | rfl | rfl | rfl | rfl <;> simp [exceptions] at m
  · subst w
    exact three_cycle
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  exact case8

theorem residual (hn : n ≤ 4) (m : w ∈ exceptions n) (p : Fin n ≃ Fin n) (r d : Bool) :
    Legal (twist w p r d) ∧ (twist w p r d).length = 6 ∧
    ∀ b, ¬ Ambient.Five (eval (twist w p r d)) b := by
  obtain ⟨hw,len⟩ := residual_shape hn m
  refine ⟨twist_legal hw p r d,?_,fun b h =>
    no_five hw (residual_check hn m) b (five_untwist hw p r d h)⟩
  cases r <;> simp [twist,len]

end Q1Grover.Borrowed.Minimum
