import Q1Grover.BorrowedBudgets
import Q1GroverTest.BorrowedGateBound
import Q1GroverTest.BorrowedProfile9Two
import Q1GroverTest.BorrowedExact

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.Ambient.Four.rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.Four.rename

/-- info: 'Q1Grover.Borrowed.Combine.Hard.four_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Combine.Hard.four_iff

/-- info: 'Q1Grover.Borrowed.Combine.Block.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Combine.Block.threshold

/-- info: 'Q1Grover.Borrowed.block_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block_three

/-- info: 'Q1Grover.Borrowed.Combine.Block.pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Combine.Block.pad

/-- info: 'Q1Grover.Borrowed.block_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block_of_budget

/-- info: 'Q1Grover.Borrowed.threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms threshold_iff

/-- info: 'Q1Grover.Borrowed.depth_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms depth_jump

/-- info: 'Q1Grover.Borrowed.strict_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strict_step

/-- info: 'Q1Grover.Borrowed.Ambient.Three.four_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.Three.four_zero

/-- info: 'Q1Grover.Borrowed.Ambient.Four.data_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.Four.data_of_zero

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.eliminate_at_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.eliminate_at_cap

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.eliminate

/-- info: 'Q1Grover.Borrowed.Ambient.Four.five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.Four.five

/-- info: 'Q1Grover.Borrowed.Ambient.Four.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.Four.capacity

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.compress

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.lower

/-- info: 'Q1Grover.Borrowed.universal_gate_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms universal_gate_budget

/-- info: 'Q1Grover.Borrowed.saturated_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms saturated_cost

/-- info: 'Q1Grover.Borrowed.saturated_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms saturated_family

example : Threshold 9 2 := (threshold_iff _ _).mpr (by decide)
example : Threshold 9 3 := (threshold_iff _ _).mpr (by decide)
example : ¬Threshold 10 3 := fun h => (by decide : ¬3 ≤ Combine.worst 10) ((threshold_iff _ _).mp h)
