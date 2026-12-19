import Q1Grover.BorrowedBridge

/-! Check the general elimination argument and both directions of the
interface to the independent, finite separation certificate. -/

open Q1Grover

/-- info: 'Q1Grover.Borrowed.Protected.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Borrowed.Protected.shape

/-- info: 'Q1Grover.Borrowed.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Borrowed.project

/-- info: 'Q1Grover.Borrowed.schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Borrowed.schedule

/-- info: 'Q1Grover.Borrowed.three_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Borrowed.three_delete

/-- info: 'Q1Grover.Borrowed.four_to_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Borrowed.four_to_five

/-- info: 'Q1Grover.BorrowedExample.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BorrowedExample.cover

/-- info: 'Q1Grover.BorrowedExample.no_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BorrowedExample.no_intersection

/-- info: 'Q1Grover.BorrowedExample.no_four_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BorrowedExample.no_four_rel

/-- info: 'Q1Grover.BorrowedExample.no_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BorrowedExample.no_three

/-- info: 'Q1Grover.BorrowedExample.four_on_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BorrowedExample.four_on_six
