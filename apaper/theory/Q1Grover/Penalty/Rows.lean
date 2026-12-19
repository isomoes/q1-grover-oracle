import Q1Grover.Penalty.Check

namespace Q1Grover.Borrowed.Sharp.Penalty

def batch (i : Nat) := ((outer.drop i).take 4).all checkRow

set_option Elab.async false
set_option maxHeartbeats 48000000
theorem b05 : batch 5 = true := by decide +kernel
theorem b09 : batch 9 = true := by decide +kernel
theorem b13 : batch 13 = true := by decide +kernel
theorem b17 : batch 17 = true := by decide +kernel
theorem b21 : batch 21 = true := by decide +kernel
theorem b25 : batch 25 = true := by decide +kernel
theorem b29 : batch 29 = true := by decide +kernel
theorem b33 : batch 33 = true := by decide +kernel
theorem b37 : batch 37 = true := by decide +kernel
theorem b41 : batch 41 = true := by decide +kernel
theorem b45 : batch 45 = true := by decide +kernel
theorem b49 : batch 49 = true := by decide +kernel
theorem b53 : batch 53 = true := by decide +kernel
theorem b57 : batch 57 = true := by decide +kernel
theorem b61 : batch 61 = true := by decide +kernel
theorem b65 : batch 65 = true := by decide +kernel
theorem b69 : batch 69 = true := by decide +kernel
theorem b73 : batch 73 = true := by decide +kernel
theorem b77 : batch 77 = true := by decide +kernel

end Q1Grover.Borrowed.Sharp.Penalty
