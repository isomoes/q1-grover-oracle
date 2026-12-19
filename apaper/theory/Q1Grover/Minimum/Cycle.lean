import Q1Grover.Minimum.Check

namespace Q1Grover.Borrowed.Minimum

set_option maxHeartbeats 4000000 in
theorem three_cycle : check (output ((exceptions 3)[0])) = true := by decide +kernel

end Q1Grover.Borrowed.Minimum
