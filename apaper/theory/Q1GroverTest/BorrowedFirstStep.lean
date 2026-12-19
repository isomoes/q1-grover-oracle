import Q1Grover.BorrowedFirstStep
import Q1GroverTest.BorrowedOne
import Q1GroverTest.BorrowedShortPadding
import Q1GroverTest.BorrowedJoint

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.one_le_worst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_le_worst

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.first_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.first_lower

/-- info: 'Q1Grover.Borrowed.first_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_family

/-- info: 'Q1Grover.Borrowed.first_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_step

/-- info: 'Q1Grover.Borrowed.zero_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_sufficient

example : ∀ (F : State (Fin 100) → State (Fin 100)) (b : Nat),
    Ambient.FourCost F b 58 → Ambient.FourCost F 0 58 :=
  (zero_sufficient 100 58).mpr (by decide)

example : ∃ F : State (Fin 100) → State (Fin 100),
    Ambient.FourCost F 1 59 ∧ ¬Ambient.FourCost F 0 59 :=
  (first_step 100 59).mpr (by decide)
