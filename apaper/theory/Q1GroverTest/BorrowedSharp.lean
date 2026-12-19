import Q1Grover.BorrowedSharp

open Q1Grover.Borrowed.Sharp

/-- info: 'Q1Grover.Borrowed.Sharp.forward' depends on axioms: [propext] -/
#guard_msgs in
#print axioms forward

/-- info: 'Q1Grover.Borrowed.Sharp.backward' depends on axioms: [propext] -/
#guard_msgs in
#print axioms backward

/-- info: 'Q1Grover.Borrowed.Sharp.serial_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms serial_lower

/-- info: 'Q1Grover.Borrowed.Sharp.data_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms data_lower

/-- info: 'Q1Grover.Borrowed.Sharp.no_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_four

/-- info: 'Q1Grover.Borrowed.Sharp.borrowed_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms borrowed_upper
