import Q1Grover.Tradeoff.Middle

/-! Split a universal Boolean check into consecutive intervals. In the
applications `xs` is the complete list of first matchings constructed
inside Lean. The generator chooses only where to break the evaluation. -/
namespace Q1Grover.Borrowed.Tradeoff.Intervals

variable {α : Type} {xs : List α} {test : α → Bool} {i count : Nat}

def part (xs : List α) (test : α → Bool) (i count : Nat) :=
  ((xs.drop i).take count).all test

theorem join (h : part xs test i count = true)
    (r : (xs.drop (i + count)).all test = true) :
    (xs.drop i).all test = true := by
  rw [← List.drop_drop] at r
  have both : (((xs.drop i).take count) ++ (xs.drop i).drop count).all test = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨h,r⟩
  rwa [List.take_append_drop] at both

theorem finish (h : xs.length = i) (test : α → Bool) :
    (xs.drop i).all test = true := by
  rw [List.drop_eq_nil_of_le h.le]
  rfl

end Q1Grover.Borrowed.Tradeoff.Intervals
