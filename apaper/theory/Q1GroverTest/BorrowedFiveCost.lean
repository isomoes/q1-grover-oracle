import Q1Grover.BorrowedFiveCost

open Q1Grover.BorrowedExample

/-- info: 'Q1Grover.BorrowedExample.FiveCost.from_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FiveCost.from_id

/-- info: 'Q1Grover.BorrowedExample.FiveCost.from_target' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FiveCost.from_target

/-- info: 'Q1Grover.BorrowedExample.FiveCost.serial_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiveCost.serial_lower

/-- info: 'Q1Grover.BorrowedExample.FiveCost.serialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiveCost.serialize

/-- info: 'Q1Grover.BorrowedExample.five_cost_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_cost_upper

/-- info: 'Q1Grover.BorrowedExample.five_cost_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_cost_lower
