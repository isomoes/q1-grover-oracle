import Q1Grover.Penalty.Sound

/-! Read both boundary masks of an arbitrary ambient five-layer circuit. -/
namespace Q1Grover.Borrowed.Sharp.Penalty
open Probe
open BorrowedExample (five dataWires)
open Cut (Mask push bits mask_ext bits_push)
open Table (basis coordinate)

def invT : Mask (Fin 5) := five 24 1 3 29 15

def unpack (s : State (Fin 5)) : State (Fin 5) :=
  five (s 1 ^^ s 2 ^^ s 3 ^^ s 4) (s 2 ^^ s 4) (s 3 ^^ s 4)
    (s 0 ^^ s 3 ^^ s 4) (s 0 ^^ s 3)

theorem inverse (s : State (Fin 5)) : unpack (target s) = s := by
  have test : ∀ a b c d e : Bool, ∀ j : Fin 5,
      unpack (target (five a b c d e)) j = five a b c d e j := by decide +kernel
  have eta : five (s 0) (s 1) (s 2) (s 3) (s 4) = s := by funext j; fin_cases j <;> rfl
  simpa only [eta] using funext (test (s 0) (s 1) (s 2) (s 3) (s 4))

theorem inv_bits (k : Nat) (j : Fin 5) :
    coordinate id k (unpack (pulse j)) = bits invT k j := by
  by_cases hk : k < 5
  · have test : ∀ i j : Fin 5, unpack (fun a => decide (a = j)) i =
        (invT j).testBit i.val := by decide +kernel
    rw [coordinate,dif_pos hk,show pulse j = fun a => decide (a = j) by
      funext a; simp [pulse]]
    exact test ⟨k,hk⟩ j
  rw [coordinate,dif_neg hk]
  have bound : ∀ i : Fin 5, invT i < 2 ^ 5 := by decide
  exact (Nat.testBit_lt_two_pow ((bound j).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hk)))).symm

variable {W : Type} {e : Fin 5 → W} {L U E V R : Layer W} {a : Mask W}

noncomputable def propagate (L U E V R : Layer W) (a : Mask W) :=
  push R (push V (push E (push U (push L a))))

theorem masks (inj : Function.Injective e) (h : Diagonal e [L,U,E,V,R])
    (ha : ZeroOutside e a) (ea : a ∘ e = basis) :
    ZeroOutside e (propagate L U E V R a) ∧
    ZeroOutside e (propagate L.dual U.dual E.dual V.dual R.dual a) ∧
    view e (propagate L U E V R a)
      (propagate L.dual U.dual E.dual V.dual R.dual a) = finalBoard := by
  have col (k) : bits (propagate L U E V R a) k = eval [L,U,E,V,R] (bits a k) := by
    simp only [propagate,bits_push,eval]
  have dual (k) (w : W) : bits (propagate L.dual U.dual E.dual V.dual R.dual a) k w =
      coordinate id k (unpack (pulse w ∘ e)) := by
    let back := L.act (U.act (E.act (V.act (R.act (pulse w)))))
    have eq := h.1 back
    simp only [eval,back,Layer.inv] at eq
    have rev : unpack (pulse w ∘ e) = back ∘ e :=
      (congrArg unpack eq).trans (inverse _)
    simp only [propagate,bits_push]
    have f := coordinate_linear e k
    rw [seed_coeff inj ha ea,rev,L.dual_coeff f,U.dual_coeff (f.pre L),
      E.dual_coeff ((f.pre L).pre U),V.dual_coeff (((f.pre L).pre U).pre E),
      R.dual_coeff ((((f.pre L).pre U).pre E).pre V)]
    simp [coordinate,back]
  refine ⟨?_,?_,?_⟩
  · intro w hw
    apply Nat.eq_of_testBit_eq
    intro k
    have hc : Clean (dataWires e) (bits a k) := fun i hi => by simp [bits,ha i hi]
    change bits (propagate L U E V R a) k w = _
    rw [col,h.2 _ hc w hw]
    simp
  · intro w hw
    have zero : pulse w ∘ e = fun _ => false :=
      funext fun i => pulse_ne fun eq => hw ⟨i,eq.symm⟩
    apply Nat.eq_of_testBit_eq
    intro k
    change bits (propagate L.dual U.dual E.dual V.dual R.dual a) k w = _
    rw [dual,zero,show unpack (fun _ => false) = fun _ => false by
      funext i; fin_cases i <;> rfl]
    simp [coordinate]
  have f : propagate L U E V R a ∘ e = matrix := by
    apply mask_ext
    intro k
    change bits (propagate L U E V R a) k ∘ e = BorrowedExample.column matrix k
    rw [col,h.1,matrix_column]
    change target (bits (a ∘ e) k) = _
    rw [ea]
    rfl
  funext j
  refine Prod.ext (congrFun f j) ?_
  apply Nat.eq_of_testBit_eq
  intro k
  have eq : pulse (e j) ∘ e = pulse j := by
    funext i; simp [pulse,inj.eq_iff]
  change bits (propagate L.dual U.dual E.dual V.dual R.dual a) k (e j) = bits invT k j
  rw [dual,eq,inv_bits]

private theorem center (L U E V R : Layer W) (a : Mask W) :
    push E (push U (push L a)) = push V (push R (propagate L U E V R a)) := by
  apply mask_ext
  intro k
  simp only [propagate,bits_push,Layer.inv]

theorem of_check (checked : outer.all checkRow = true)
    (inj : Function.Injective e) (h : Diagonal e [L,U,E,V,R]) :
    18 ≤ localCharge e [L,U,E,V,R] := by
  obtain ⟨a,ha,ea⟩ := seed inj
  obtain ⟨hc,hd,ec⟩ := masks inj h ha ea
  have startEq : view e a a = start :=
    funext fun j => Prod.ext (congrFun ea j) (congrFun ea j)
  exact sound checked inj ha startEq hc hd ec (center L U E V R a)
    (center L.dual U.dual E.dual V.dual R.dual a)

end Q1Grover.Borrowed.Sharp.Penalty
