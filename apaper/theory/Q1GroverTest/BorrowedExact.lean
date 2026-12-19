import Q1Grover.BorrowedExact
import Q1GroverTest.BorrowedAmbient
import Q1GroverTest.BorrowedWorst
import Q1GroverTest.BorrowedTable
import Q1GroverTest.BorrowedSix

open Q1Grover.Borrowed

/-! Audit the uniform checker, the six closed certificates, and both
quantifier orders in the final result. -/

/-- info: 'Q1Grover.Borrowed.Probe.shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Probe.shrink

/-- info: 'Q1Grover.Borrowed.Probe.outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Probe.outer

/-- info: 'Q1Grover.Borrowed.Probe.fixed_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Probe.fixed_of

/-- info: 'Q1Grover.Borrowed.Probe.Fixed.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Probe.Fixed.paired

/-- info: 'Q1Grover.Borrowed.Probe.isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Probe.isolated

/-- info: 'Q1Grover.Borrowed.Probe.Certificate.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Probe.Certificate.block

/-- info: 'Q1Grover.Borrowed.Profile5.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Profile5.block

/-- info: 'Q1Grover.Borrowed.Profile6.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Profile6.block

/-- info: 'Q1Grover.Borrowed.Profile8.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Profile8.block

/-- info: 'Q1Grover.Borrowed.Profile9.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Profile9.block

/-- info: 'Q1Grover.Borrowed.Profile12.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Profile12.block

/-- info: 'Q1Grover.Borrowed.Profile15.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Profile15.block

/-- info: 'Q1Grover.Borrowed.DataFour.width_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DataFour.width_zero

/-- info: 'Q1Grover.Borrowed.kStar_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kStar_upper

/-- info: 'Q1Grover.Borrowed.Ambient.Four.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.Four.upper

/-- info: 'Q1Grover.Borrowed.worst_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms worst_attained

/-- info: 'Q1Grover.Borrowed.exact_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_width

/-- info: 'Q1Grover.Borrowed.universal_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms universal_budget

example : (List.range 16).map Combine.worst = [0,0,0,0,0,1,1,1,2,3,2,3,4,3,4,5] := by
  decide +kernel
