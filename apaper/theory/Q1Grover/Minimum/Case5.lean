import Q1Grover.Minimum.Check

namespace Q1Grover.Borrowed.Minimum

set_option maxHeartbeats 60000000 in
theorem case5 : check (output ((exceptions 4)[4])) = true := by decide +kernel

end Q1Grover.Borrowed.Minimum
