import Q1Grover.BorrowedResidue
import Q1GroverTest.BorrowedResidueIdle
import Q1GroverTest.BorrowedResidueMoves

open Q1Grover.Borrowed.Width

/-- info: 'Q1Grover.Borrowed.Width.Best.spare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Best.spare

/-- info: 'Q1Grover.Borrowed.Width.best_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms best_form

/-- info: 'Q1Grover.Borrowed.Width.residue_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residue_bound
