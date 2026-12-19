import Q1Grover.BorrowedNine
import Q1GroverTest.BorrowedNineObservation
import Q1GroverTest.BorrowedNineCopies

open Q1Grover.Borrowed.Nine

/-! Audit both the kernel reductions and the theorems discharging
the local rigidity hypothesis in the parallel constructions. -/

/-- info: 'Q1Grover.Borrowed.Nine.Filter.checked₁' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Filter.checked₁

/-- info: 'Q1Grover.Borrowed.Nine.Filter.checked₂' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Filter.checked₂

/-- info: 'Q1Grover.Borrowed.Nine.Filter.reduced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Filter.reduced

/-- info: 'Q1Grover.Borrowed.Nine.Filter.checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Filter.checked

/-- info: 'Q1Grover.Borrowed.Nine.Filter.outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Filter.outer

/-- info: 'Q1Grover.Borrowed.Nine.inner_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inner_checked

/-- info: 'Q1Grover.Borrowed.Nine.required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms required

/-- info: 'Q1Grover.Borrowed.Nine.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rigidity

/-- info: 'Q1Grover.Borrowed.Nine.isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isolated

/-- info: 'Q1Grover.Borrowed.Nine.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms threshold

/-- info: 'Q1Grover.Borrowed.Nine.optimal_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms optimal_cost
