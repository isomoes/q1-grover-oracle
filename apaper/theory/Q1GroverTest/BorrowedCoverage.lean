import Q1Grover.BorrowedCoverage

open Q1Grover.Borrowed

/-- info: 'Q1Grover.Borrowed.Width.idle_mixed' does not depend on any axioms -/
#guard_msgs in
#print axioms Width.idle_mixed

/-- info: 'Q1Grover.Borrowed.Width.idle_reduce_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.idle_reduce_cost

/-- info: 'Q1Grover.Borrowed.Width.mem_busy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.mem_busy

/-- info: 'Q1Grover.Borrowed.Width.mem_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.mem_ports

/-- info: 'Q1Grover.Borrowed.Width.busy_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.busy_card

/-- info: 'Q1Grover.Borrowed.Width.ports_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.ports_card

/-- info: 'Q1Grover.Borrowed.Width.front_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.front_idle

/-- info: 'Q1Grover.Borrowed.GateBound.Tight.partnerAV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GateBound.Tight.partnerAV

/-- info: 'Q1Grover.Borrowed.GateBound.Tight.partnerBV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GateBound.Tight.partnerBV

/-- info: 'Q1Grover.Borrowed.Ambient.FourCost.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ambient.FourCost.coverage
