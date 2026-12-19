import Q1Grover.BorrowedBlocks
import Q1GroverTest.BorrowedDual
import Q1GroverTest.BorrowedObservation

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.Cut.checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cut.checked

/-- info: 'Q1Grover.Borrowed.Cut.first_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.first_forced

/-- info: 'Q1Grover.Borrowed.Copies.five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Copies.five

/-- info: 'Q1Grover.Borrowed.Copies.four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Copies.four

/-- info: 'Q1Grover.Borrowed.Copies.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Copies.lower

/-- info: 'Q1Grover.Borrowed.Copies.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Copies.threshold
