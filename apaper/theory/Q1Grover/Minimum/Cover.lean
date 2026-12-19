import Q1Grover.Minimum.CoverSound
import Q1Grover.Minimum.CoverData

/-! Data-only coverage through width four. The command
`python3 -B apaper/code/borrowed_depth/minimum/emit_cover.py` at the project
root prints `CoverData.lean` on standard output.
The representatives are hints. Neither their orbit counts nor minimality
of their lengths are hypotheses of the proof. -/
namespace Q1Grover.Borrowed.Minimum

theorem cover {n : Nat} (hn : n ≤ 4) (F : State (Fin n) → State (Fin n))
    (lin : ∀ x y, F (addBits x y) = addBits (F x) (F y))
    (inj : Function.Injective F) : Covered F := by
  match n with
  | 0 => exact Cert.sound Cert.check0 lin inj
  | 1 => exact Cert.sound Cert.check1 lin inj
  | 2 => exact Cert.sound Cert.check2 lin inj
  | 3 => exact Cert.sound Cert.check3 lin inj
  | 4 => exact Cert.sound Cert.check4 lin inj
  | _+5 => omega

end Q1Grover.Borrowed.Minimum
