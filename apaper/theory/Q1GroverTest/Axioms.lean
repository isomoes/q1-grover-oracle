import Q1Grover

/-! Build-checked axiom audit: the main results use only Lean's standard axioms. -/

/-- info: 'Q1Grover.PredicateComputation.clean_oracle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Q1Grover.PredicateComputation.clean_oracle

/-- info: 'Q1Grover.CircuitOracle.clean_oracle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.CircuitOracle.clean_oracle

/-- info: 'Q1Grover.CircuitOracle.count_circuit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.CircuitOracle.count_circuit

/-- info: 'Q1Grover.Circuit.run_of_phaseFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.Circuit.run_of_phaseFree

/-- info: 'Q1Grover.Transcript.uniqueKey_iff_markedCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.Transcript.uniqueKey_iff_markedCount

/-- info: 'Q1Grover.AES128.clean_oracle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.AES128.clean_oracle

/-- info: 'Q1Grover.AES128.count_oracle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.AES128.count_oracle

/-- info: 'Q1Grover.AES128.markedCount_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.AES128.markedCount_bounds

/-- info: 'Q1Grover.PathCX.Layout.Correct.low_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.Correct.low_right

/-- info: 'Q1Grover.PathCX.Layout.Correct.dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.Correct.dominates

/-- info: 'Q1Grover.PathCX.Layout.word_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.word_correct

/-- info: 'Q1Grover.PathCX.Layout.word_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.word_count

/-- info: 'Q1Grover.PathCX.Layout.budgets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.budgets_iff

/-- info: 'Q1Grover.PathCX.Layout.cutBounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.cutBounds_iff

/-- info: 'Q1Grover.PathCX.Layout.Correct.center_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.Correct.center_le

/-- info: 'Q1Grover.PathCX.Layout.correct_iff_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.correct_iff_coherent

/-- info: 'Q1Grover.PathCX.Layout.gap_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.gap_iff

/-- info: 'Q1Grover.PathCX.Layout.Gap.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.Gap.unique

/-- info: 'Q1Grover.PathCX.Layout.Gap.pareto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.Gap.pareto

/-- info: 'Q1Grover.PathCX.Layout.Correct.dominates_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.Correct.dominates_gap

/-- info: 'Q1Grover.PathCX.Layout.pareto_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Q1Grover.PathCX.Layout.pareto_iff

