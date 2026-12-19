import Q1Grover.BorrowedTwo
import Q1GroverTest.BorrowedTwoExchange
import Q1GroverTest.BorrowedTwoFork
import Q1GroverTest.BorrowedTwoShift
import Q1GroverTest.BorrowedTwoDifferent
import Q1GroverTest.BorrowedTwoClosed

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.Two.Optimal.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Two.Optimal.dual

/-- info: 'Q1Grover.Borrowed.Two.lower_of_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Two.lower_of_overlap

/-- info: 'Q1Grover.Borrowed.Two.open_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Two.open_side

/-- info: 'Q1Grover.Borrowed.Two.overlap_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Two.overlap_min

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.two_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.two_lower
