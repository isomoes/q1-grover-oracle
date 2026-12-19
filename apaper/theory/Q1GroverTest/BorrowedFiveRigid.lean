import Q1Grover.BorrowedFiveParallel
import Q1GroverTest.BorrowedFiveCost

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.Profile5.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Profile5.model

/-- info: 'Q1Grover.Borrowed.Profile5.rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Profile5.rigid

/-- info: 'Q1Grover.Borrowed.Copies.four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Copies.four_le

/-- info: 'Q1Grover.Borrowed.Copies.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Copies.full

/-- info: 'Q1Grover.Borrowed.Copies.layer_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Copies.layer_lower

/-- info: 'Q1Grover.Borrowed.Copies.cost_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Copies.cost_lower

/-- info: 'Q1Grover.Borrowed.Copies.optimal_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Copies.optimal_cost
