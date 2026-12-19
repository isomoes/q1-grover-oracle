import Q1Grover.Minimum.Check

namespace Q1Grover.Borrowed.Minimum

set_option maxHeartbeats 60000000 in
theorem case2 : check (output ((exceptions 4)[1])) = true := by decide +kernel

end Q1Grover.Borrowed.Minimum
