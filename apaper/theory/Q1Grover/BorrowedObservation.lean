import Q1Grover.BorrowedObservationLocal

/-! The forward and backward observations agree at the middle cut,
simultaneously for the original circuit and its inverse transpose. -/

namespace Q1Grover.Borrowed.Cut

open BorrowedExample (initial matrix five target dataWires matrix_column layers)

variable {W : Type} {e : Index → W} {L U V R : Layer W}

theorem dual_column (k : Nat) :
    bits (five 31 6 26 7 8) k = dualTarget (bits initial k) := by
  have eq : five 31 6 26 7 8 =
      five (initial 0 ^^^ initial 1 ^^^ initial 2 ^^^ initial 3 ^^^ initial 4)
        (initial 1 ^^^ initial 2) (initial 1 ^^^ initial 3 ^^^ initial 4)
        (initial 0 ^^^ initial 1 ^^^ initial 2) (initial 3) := rfl
  rw [eq]
  funext i
  fin_cases i <;> simp [bits, dualTarget, five, Nat.testBit_xor]

theorem input_mask (inj : Function.Injective e) :
    ∃ x : Mask W, Supported e x ∧ x ∘ e = initial := by
  classical
  let x : Mask W := fun w => if h : dataWires e w then initial (Classical.choose h) else 0
  refine ⟨x,fun w hw => by simp [x,hw],?_⟩
  funext i
  have hi : dataWires e (e i) := ⟨i,rfl⟩
  simp only [Function.comp_apply, x, dif_pos hi, inj (Classical.choose_spec hi)]

noncomputable def propagate (L U V R : Layer W) (x : Mask W) :=
  push R (push V (push U (push L x)))

theorem midpoint (L U V R : Layer W) (x : Mask W) :
    push V (push R (propagate L U V R x)) = push U (push L x) := by
  apply mask_ext
  intro k
  simp only [propagate, bits_push, Layer.inv]

theorem mask_output {x : Mask W} {y : Mask Index}
    (clean : ∀ k, Clean (dataWires e) (run L U V R (bits x k)))
    (eq : ∀ k, run L U V R (bits x k) ∘ e = bits y k) :
    Supported e (propagate L U V R x) ∧ propagate L U V R x ∘ e = y := by
  have col (k) : bits (propagate L U V R x) k = run L U V R (bits x k) := by
    simp only [propagate, bits_push, run]
  constructor
  · intro w hw
    apply Nat.eq_of_testBit_eq
    intro k
    change bits (propagate L U V R x) k w = _
    rw [col, clean k w hw]
    simp
  apply mask_ext
  intro k
  change bits (propagate L U V R x) k ∘ e = _
  rw [col, eq]

/-- An actual four-layer implementation on any ambient wire type supplies
all three local conditions, with a single common midpoint board. -/
theorem observable (inj : Function.Injective e)
    (h : ∀ s, run L U V R s ∘ e = target (s ∘ e))
    (pres : ∀ t, Clean (dataWires e) t → Clean (dataWires e) (run L U V R t)) :
    Observable e L R := by
  obtain ⟨x,hx,ex⟩ := input_mask inj
  have input (k) : bits x k ∘ e = bits initial k := by
    change bits (x ∘ e) k = _
    rw [ex]
  have d (k) := run_dual_clean inj h _ (hx.clean k)
  obtain ⟨hy,ey⟩ := mask_output (y := matrix) (fun k => pres _ (hx.clean k)) (by
    intro k
    rw [h, input]
    exact (matrix_column k).symm)
  obtain ⟨hz,ez⟩ := mask_output (y := five 31 6 26 7 8) (fun k => (d k).1) (by
    intro k
    rw [(d k).2, input, dual_column])
  have first : start = board e x x :=
    funext fun i => Prod.ext (congrFun ex i).symm (congrFun ex i).symm
  have last : finish = board e (propagate L U V R x)
      (propagate L.dual U.dual V.dual R.dual x) :=
    funext fun i => Prod.ext (congrFun ey i).symm (congrFun ez i).symm
  obtain ⟨l,ml,il⟩ := inside_exists inj L
  obtain ⟨r,mr,ir⟩ := inside_exists inj R
  refine ⟨l,ml,r,mr,il,ir,board e (push U (push L x)) (push U.dual (push L.dual x)),?_⟩
  rw [first, last, il.outer inj ml hx hx, ir.outer inj mr hy hz]
  refine ⟨reach_two L U hx hx, ?_, fun send => weak_two inj send U hx hx⟩
  intro j
  simpa only [midpoint] using reach_two R V hy hz j

end Q1Grover.Borrowed.Cut
