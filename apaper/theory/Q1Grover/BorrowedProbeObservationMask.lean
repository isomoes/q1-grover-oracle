import Q1Grover.BorrowedProbeModel

/-! Read the inverse transpose one bit at a time. The functional for
column k pulls back to coordinate k of the inverse block map. -/

namespace Q1Grover.Borrowed.Probe

open Cut (Mask bits propagate bits_push mask_ext)
open Table (basis coordinate)

variable {n : Nat} {W : Type} {e : Fin n → W} {L U V R : Layer W}
  {F : State (Fin n) → State (Fin n)} {m d : Mask (Fin n)}

theorem coordinate_linear (e : Fin n → W) (k : Nat) : LinearBit (coordinate e k) := by
  intro s t
  unfold coordinate
  split <;> rfl

def ZeroOutside (e : Fin n → W) (a : Mask W) := ∀ w, ¬inside e w → a w = 0

theorem seed (inj : Function.Injective e) :
    ∃ a : Mask W, ZeroOutside e a ∧ a ∘ e = basis := by
  classical
  let a : Mask W := fun w => if h : inside e w then basis (Classical.choose h) else 0
  refine ⟨a,fun w hw => by simp [a,hw],?_⟩
  funext i
  have hi : inside e (e i) := ⟨i,rfl⟩
  simp only [Function.comp_apply, a, dif_pos hi, inj (Classical.choose_spec hi)]

variable {a : Mask W}

theorem seed_coeff (inj : Function.Injective e) (ha : ZeroOutside e a)
    (ea : a ∘ e = basis) (k : Nat) :
    bits a k = coordinate e k ∘ pulse := by
  funext w
  by_cases hw : inside e w
  · obtain ⟨i,rfl⟩ := hw
    have ai : a (e i) = basis i := congrFun ea i
    rw [bits, ai, basis, Nat.testBit_two_pow, Function.comp_apply, coordinate]
    split
    · simp [pulse, inj.eq_iff, Fin.ext_iff, eq_comm]
    · rename_i hk
      simp [show i.val ≠ k by omega]
  simp only [bits, ha w hw, Function.comp_apply, coordinate]
  split
  · rw [pulse_ne (fun eq => hw ⟨_,eq.symm⟩)]
    simp
  simp

theorem output_masks (model : Table.Model F m d) (inj : Function.Injective e)
    (h : ∀ s, run L U V R s ∘ e = F (s ∘ e))
    (pres : ∀ t, Clean (inside e) t → Clean (inside e) (run L U V R t))
    (ha : ZeroOutside e a) (ea : a ∘ e = basis) :
    ZeroOutside e (propagate L U V R a) ∧ propagate L U V R a ∘ e = m ∧
    ZeroOutside e (propagate L.dual U.dual V.dual R.dual a) ∧
      propagate L.dual U.dual V.dual R.dual a ∘ e = d := by
  obtain ⟨unpack,inv,uz,inverse_bits⟩ := model.inv
  have col (k) : bits (propagate L U V R a) k = run L U V R (bits a k) := by
    simp only [propagate, bits_push, run]
  have dual (k) (w : W) : bits (propagate L.dual U.dual V.dual R.dual a) k w =
      coordinate id k (unpack (pulse w ∘ e)) := by
    have eq := h (run R V U L (pulse w))
    rw [undo] at eq
    have rev : unpack (pulse w ∘ e) = run R V U L (pulse w) ∘ e :=
      (congrArg unpack eq).trans (inv _)
    simp only [propagate, bits_push]
    rw [seed_coeff inj ha ea, rev]
    exact congrFun (run_dual_coeff L U V R (coordinate_linear e k)) w
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw
    apply Nat.eq_of_testBit_eq
    intro k
    have hc : Clean (inside e) (bits a k) := fun i hi => by simp [bits,ha i hi]
    change bits (propagate L U V R a) k w = _
    rw [col, pres _ hc w hw]
    simp
  · apply mask_ext
    intro k
    change bits (propagate L U V R a) k ∘ e = _
    rw [col,h,model.matrix_bits]
    change F (bits (a ∘ e) k) = _
    rw [ea]
  · intro w hw
    have zero : pulse w ∘ e = fun _ => false :=
      funext fun i => pulse_ne fun eq => hw ⟨i,eq.symm⟩
    apply Nat.eq_of_testBit_eq
    intro k
    change bits (propagate L.dual U.dual V.dual R.dual a) k w = _
    rw [dual,zero,uz]
    simp [coordinate]
  apply mask_ext
  intro k
  funext j
  have eq : pulse (e j) ∘ e = pulse j := by
    funext i; simp [pulse,inj.eq_iff]
  change bits (propagate L.dual U.dual V.dual R.dual a) k (e j) = _
  rw [dual,eq,inverse_bits]

end Q1Grover.Borrowed.Probe
