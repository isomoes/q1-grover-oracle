import Q1Grover.Penalty.Check
namespace Q1Grover.Borrowed.Sharp.Penalty

set_option maxHeartbeats 12000000 in
theorem first : checkRow outer[0] = true := by decide +kernel

def chunk (i n : Nat) := ((outer.drop i).take n).all checkRow

set_option maxHeartbeats 35000000 in
theorem next : chunk 1 4 = true := by decide +kernel

end Q1Grover.Borrowed.Sharp.Penalty
