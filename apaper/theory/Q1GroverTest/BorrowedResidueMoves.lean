import Q1Grover.BorrowedResidueMoves

open Q1Grover.Borrowed.Width

/-- info: 'Q1Grover.Borrowed.Width.Form.rev' does not depend on any axioms -/
#guard_msgs in
#print axioms Form.rev

/-- info: 'Q1Grover.Borrowed.Width.Best.minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Best.minimal

/-- info: 'Q1Grover.Borrowed.Width.Best.rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Best.rev

/-- info: 'Q1Grover.Borrowed.Width.Best.leftA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Best.leftA

/-- info: 'Q1Grover.Borrowed.Width.Best.leftB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Best.leftB

/-- info: 'Q1Grover.Borrowed.Width.Best.partnerA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Best.partnerA

/-- info: 'Q1Grover.Borrowed.Width.Best.partnerB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Best.partnerB
