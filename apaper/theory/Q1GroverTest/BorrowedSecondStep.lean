import Q1Grover.BorrowedSecondStep
import Q1GroverTest.BorrowedTwo
import Q1GroverTest.BorrowedPair8
import Q1GroverTest.BorrowedPair9
import Q1GroverTest.BorrowedFirstStep

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.two_le_worst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_le_worst

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.second_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.second_lower

/-- info: 'Q1Grover.Borrowed.second_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms second_upper

/-- info: 'Q1Grover.Borrowed.second_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms second_family

/-- info: 'Q1Grover.Borrowed.second_step_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms second_step_sufficient

/-- info: 'Q1Grover.Borrowed.second_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms second_step

/-- info: 'Q1Grover.Borrowed.one_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_sufficient

example : ∀ (F : State (Fin 9) → State (Fin 9)) (b : Nat),
    Ambient.FourCost F b 18 → Ambient.FourCost F 1 18 :=
  (one_sufficient 9 18).mpr (by decide)

example : ∃ F : State (Fin 9) → State (Fin 9),
    Ambient.FourCost F 2 19 ∧ ¬Ambient.Four F 1 :=
  second_step_sufficient 9 19 (by decide) (by decide)
