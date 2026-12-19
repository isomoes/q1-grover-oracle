import Q1Grover.Swap.Boundary
import Q1Grover.Swap.Minimal

/-! Separate audit of the five-slot deletion and feasibility theorems. -/
open Q1Grover.Borrowed.Swap

/-- info: 'Q1Grover.Borrowed.Swap.equal_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms equal_change

/-- info: 'Q1Grover.Borrowed.Swap.center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms center

/-- info: 'Q1Grover.Borrowed.Swap.center_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms center_involutive

/-- info: 'Q1Grover.Borrowed.Swap.direct_or_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms direct_or_path

/-- info: 'Q1Grover.Borrowed.Swap.flank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flank

/-- info: 'Q1Grover.Borrowed.Swap.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reduce

/-- info: 'Q1Grover.Borrowed.Swap.Half.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Half.retained

/-- info: 'Q1Grover.Borrowed.Swap.Half.turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Half.turn

/-- info: 'Q1Grover.Borrowed.Swap.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms complete

/-- info: 'Q1Grover.Borrowed.Swap.traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traces

/-- info: 'Q1Grover.Borrowed.Swap.Simple.works' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Simple.works

/-- info: 'Q1Grover.Borrowed.Swap.assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assemble

/-- info: 'Q1Grover.Borrowed.Swap.Works.triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Works.triple

/-- info: 'Q1Grover.Borrowed.Swap.visits' does not depend on any axioms -/
#guard_msgs in
#print axioms visits

/-- info: 'Q1Grover.Borrowed.Swap.Works.involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Works.involutive

/-- info: 'Q1Grover.Borrowed.Swap.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms necessary

/-- info: 'Q1Grover.Borrowed.Swap.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extract

/-- info: 'Q1Grover.Borrowed.Swap.temporal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms temporal_iff

/-- info: 'Q1Grover.Borrowed.Swap.static_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms static_iff

/-- info: 'Q1Grover.Borrowed.Swap.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extension

/-- info: 'Q1Grover.Borrowed.Swap.minimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimal_iff

/-- info: 'Q1Grover.Borrowed.Swap.resource_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resource_iff

/-- info: 'Q1Grover.Borrowed.Swap.square_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_lower

/-- info: 'Q1Grover.Borrowed.Swap.square_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_six

/-- info: 'Q1Grover.Borrowed.Swap.triangle_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triangle_pair

/-- info: 'Q1Grover.Borrowed.Swap.triangle_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triangle_lower

/-- info: 'Q1Grover.Borrowed.Swap.triangle_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triangle_six
