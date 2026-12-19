import Q1Grover.Minimum.Separation

/-! Axiom audit for the extension to arbitrary depths. Keep this target
separate from the earlier, frozen `Q1GroverTest.Borrowed` audit. -/
open Q1Grover.Borrowed.Minimum

/- Register and deadline semantics. -/

/-- info: 'Q1Grover.Borrowed.Minimum.Within.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Within.mono

/-- info: 'Q1Grover.Borrowed.Minimum.Plain.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Plain.mono

/-- info: 'Q1Grover.Borrowed.Minimum.Plain.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Plain.within

/-- info: 'Q1Grover.Borrowed.Minimum.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_iff

/-- info: 'Q1Grover.Borrowed.Minimum.Legal.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Legal.plain

/-- info: 'Q1Grover.Borrowed.Minimum.Within.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Within.linear

/-- info: 'Q1Grover.Borrowed.Minimum.Within.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Within.padded

/-- info: 'Q1Grover.Borrowed.Minimum.within_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms within_three

/-- info: 'Q1Grover.Borrowed.Minimum.within_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms within_four

/-- info: 'Q1Grover.Borrowed.Minimum.within_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms within_five

/-- info: 'Q1Grover.Borrowed.Minimum.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms short

/- Symmetries. -/

/-- info: 'Q1Grover.Borrowed.Minimum.twist_legal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twist_legal

/-- info: 'Q1Grover.Borrowed.Minimum.reverse_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reverse_eval

/-- info: 'Q1Grover.Borrowed.Minimum.flip_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flip_twice

/-- info: 'Q1Grover.Borrowed.Minimum.dual_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dual_act

/-- info: 'Q1Grover.Borrowed.Minimum.five_untwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_untwist

/- Matrix encoding and coverage. -/

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cert.get

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.pack_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cert.pack_lt

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.digit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cert.digit

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.unpack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cert.unpack

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.power_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.power_sound

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.power_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.power_rows

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cert.encode

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.matrix

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.sum_eq

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.zero_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cert.zero_eq

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.apply_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.apply_dot

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.nonsingular

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.run_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.run_bounded

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.eval_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.eval_linear

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.mark_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.mark_sound

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.twist_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cert.twist_small

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.orbit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.orbit_sound

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.sound

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.check0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cert.check0

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.check1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cert.check1

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.check2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.check2

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.check3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.check3

/-- info: 'Q1Grover.Borrowed.Minimum.Cert.check4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cert.check4

/-- info: 'Q1Grover.Borrowed.Minimum.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cover

/- Projection, matching and test soundness. -/

/-- info: 'Q1Grover.Borrowed.Minimum.Via.dual' does not depend on any axioms -/
#guard_msgs in
#print axioms Via.dual

/-- info: 'Q1Grover.Borrowed.Minimum.Via.unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Via.unique

/-- info: 'Q1Grover.Borrowed.Minimum.Via.free_at' does not depend on any axioms -/
#guard_msgs in
#print axioms Via.free_at

/-- info: 'Q1Grover.Borrowed.Minimum.forced_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forced_path

/-- info: 'Q1Grover.Borrowed.Minimum.accepts_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepts_zero

/-- info: 'Q1Grover.Borrowed.Minimum.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms project

/-- info: 'Q1Grover.Borrowed.Minimum.survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms survives

/-- info: 'Q1Grover.Borrowed.Minimum.blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blocked

/-- info: 'Q1Grover.Borrowed.Minimum.no_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_five

/- Concrete obstructions and all their images. -/

/-- info: 'Q1Grover.Borrowed.Minimum.three_cycle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms three_cycle

/-- info: 'Q1Grover.Borrowed.Minimum.case1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms case1

/-- info: 'Q1Grover.Borrowed.Minimum.case2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms case2

/-- info: 'Q1Grover.Borrowed.Minimum.case3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms case3

/-- info: 'Q1Grover.Borrowed.Minimum.case4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms case4

/-- info: 'Q1Grover.Borrowed.Minimum.case5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms case5

/-- info: 'Q1Grover.Borrowed.Minimum.case6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms case6

/-- info: 'Q1Grover.Borrowed.Minimum.case7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms case7

/-- info: 'Q1Grover.Borrowed.Minimum.case8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms case8

/-- info: 'Q1Grover.Borrowed.Minimum.residual_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_shape

/-- info: 'Q1Grover.Borrowed.Minimum.residual_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms residual_check

/-- info: 'Q1Grover.Borrowed.Minimum.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual

/- Main statements. -/

/-- info: 'Q1Grover.Borrowed.Minimum.dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dichotomy

/-- info: 'Q1Grover.Borrowed.Minimum.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms small

/-- info: 'Q1Grover.Borrowed.Minimum.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family

/-- info: 'Q1Grover.Borrowed.Minimum.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first

/-- info: 'Q1Grover.Borrowed.Minimum.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimum
