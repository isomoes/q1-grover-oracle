import Q1Grover.BorrowedJoint
import Q1GroverTest.BorrowedCoverage
import Q1GroverTest.BorrowedPadding

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.le_jointBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_jointBound

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.minimum

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.joint

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.necessary

/-- info: 'Q1Grover.Borrowed.joint_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_family

/-- info: 'Q1Grover.Borrowed.joint_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_step

/-- info: 'Q1Grover.Borrowed.joint_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_universal

example : jointBound 9 23 = 2 := by decide
example : jointBound 9 24 = 3 := by decide
example : jointBound 10 25 = 2 := by decide
example : jointBound 11 25 = 3 := by decide
example : jointBound 100 4 = 0 := by decide
