import Q1Grover.BorrowedPenalty
import Q1GroverTest.BorrowedSharp

open Q1Grover.Borrowed.Sharp

/-- info: 'Q1Grover.Borrowed.Sharp.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms width

/-- info: 'Q1Grover.Borrowed.Sharp.data_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms data_cost

/-- info: 'Q1Grover.Borrowed.Sharp.borrowed_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms borrowed_cost

/-- info: 'Q1Grover.Borrowed.Sharp.penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms penalty
