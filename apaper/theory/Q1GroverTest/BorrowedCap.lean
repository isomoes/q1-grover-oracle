import Q1Grover.BorrowedCap
import Q1GroverTest.BorrowedSecondStep

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.le_capWidth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_capWidth

/-- info: 'Q1Grover.Borrowed.capWidth_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms capWidth_le

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.cap_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.cap_minimum

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.at_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.at_cap

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.cap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.cap_lower

/-- info: 'Q1Grover.Borrowed.cap_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cap_family

/-- info: 'Q1Grover.Borrowed.cap_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cap_threshold

/-- info: 'Q1Grover.Borrowed.cap_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cap_step

/-- info: 'Q1Grover.Borrowed.cap_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cap_universal

/-- info: 'Q1Grover.Borrowed.cap_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cap_jump

example : capWidth 0 0 = 0 ∧ capWidth 4 100 = 0 ∧ capWidth 5 11 = 0 ∧
    capWidth 5 12 = 1 ∧ capWidth 8 18 = 1 ∧ capWidth 8 19 = 2 := by decide

example : [13,14,18,19,23,24,100].map (capWidth 9) = [0,1,1,2,2,3,3] := by decide

example : ∀ (F : State (Fin 10) → State (Fin 10)) (b : Nat),
    Ambient.FourCost F b 100 → Ambient.FourCost F 2 100 :=
  (cap_universal 10 100 2).mpr (by decide)
