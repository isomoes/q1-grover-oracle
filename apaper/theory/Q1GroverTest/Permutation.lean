import Q1Grover.Permutation.Depth

/-! Separate audit for coordinate permutations. -/
open Q1Grover.Borrowed.Permutation

/-- info: 'Q1Grover.Borrowed.Permutation.Reduced.dual' does not depend on any axioms -/
#guard_msgs in
#print axioms Reduced.dual

/-- info: 'Q1Grover.Borrowed.Permutation.Adj.unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Adj.unique

/-- info: 'Q1Grover.Borrowed.Permutation.Isolated.dual' does not depend on any axioms -/
#guard_msgs in
#print axioms Isolated.dual

/-- info: 'Q1Grover.Borrowed.Permutation.strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strip

/-- info: 'Q1Grover.Borrowed.Permutation.Reduced.own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Reduced.own

/-- info: 'Q1Grover.Borrowed.Permutation.Reduced.label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Reduced.label

/-- info: 'Q1Grover.Borrowed.Permutation.Meets.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Meets.reverse

/-- info: 'Q1Grover.Borrowed.Permutation.Meets.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Meets.cut

/-- info: 'Q1Grover.Borrowed.Permutation.Cut.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.dual

/-- info: 'Q1Grover.Borrowed.Permutation.Cut.label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.label

/-- info: 'Q1Grover.Borrowed.Permutation.Cut.changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.changed

/-- info: 'Q1Grover.Borrowed.Permutation.Cut.involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.involutive

/-- info: 'Q1Grover.Borrowed.Permutation.Isolated.reverse' does not depend on any axioms -/
#guard_msgs in
#print axioms Isolated.reverse

/-- info: 'Q1Grover.Borrowed.Permutation.Cut.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.pair

/-- info: 'Q1Grover.Borrowed.Permutation.Cut.overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.overlap

/-- info: 'Q1Grover.Borrowed.Permutation.Cut.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cut.restore

/-- info: 'Q1Grover.Borrowed.Permutation.two_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_identity

/-- info: 'Q1Grover.Borrowed.Permutation.five_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_involutive

/-- info: 'Q1Grover.Borrowed.Permutation.three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three

/-- info: 'Q1Grover.Borrowed.Permutation.six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms six

/-- info: 'Q1Grover.Borrowed.Permutation.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two

/-- info: 'Q1Grover.Borrowed.Permutation.five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five

/-- info: 'Q1Grover.Borrowed.Permutation.classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classification

/-- info: 'Q1Grover.Borrowed.Permutation.exact_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_depth

/-- info: 'Q1Grover.Borrowed.Permutation.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stable
