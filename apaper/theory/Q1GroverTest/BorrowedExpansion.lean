import Q1Grover.BorrowedExpansion

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.Relay.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.forward

/-- info: 'Q1Grover.Borrowed.Relay.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.backward

/-- info: 'Q1Grover.Borrowed.Expansion.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Expansion.correct

/-- info: 'Q1Grover.Borrowed.Expansion.restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Expansion.restores

/-- info: 'Q1Grover.Borrowed.Expansion.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Expansion.independent

/-- info: 'Q1Grover.Borrowed.Expansion.reexpand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Expansion.reexpand

/-- info: 'Q1Grover.Borrowed.Expansion.active_only' does not depend on any axioms -/
#guard_msgs in
#print axioms Expansion.active_only

/-- info: 'Q1Grover.Borrowed.Expansion.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Expansion.normalize
