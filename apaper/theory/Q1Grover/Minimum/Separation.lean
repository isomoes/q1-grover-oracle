import Q1Grover.Minimum.Deadline
import Q1Grover.Minimum.Cover
import Q1Grover.Minimum.Residual
import Q1Grover.BorrowedCap

/-! The smallest data register on which borrowing can improve depth.
`Within F b d` allows an arbitrary list of at most d matching layers.
No depth bound is imposed on a potential separation in `minimum`. -/
namespace Q1Grover.Borrowed.Minimum
open Ambient Combine

variable {n b d k : Nat} {F : State (Fin n) → State (Fin n)}

/-- The only remaining actions need six layers for every workspace size.
The second alternative also supplies a six-layer data-only realization. -/
theorem dichotomy (hn : n ≤ 4)
    (lin : ∀ x y, F (addBits x y) = addBits (F x) (F y))
    (inj : Function.Injective F) :
    Plain F 5 ∨ (Plain F 6 ∧ ∀ b, ¬ Within F b 5) := by
  rcases cover hn F lin inj with ⟨w,hw,t,rfl⟩ | ⟨w,m,p,r,s,rfl⟩
  · exact .inl (hw.plain.mono t)
  obtain ⟨legal,len,blocked⟩ := residual hn m p r s
  exact .inr ⟨legal.plain.mono len.le,fun b h => blocked b (within_five.mp h)⟩

/-- Borrowing cannot reduce depth at any deadline on at most four data
wires. Linearity and injectivity follow from the realization itself. -/
theorem small (hn : n ≤ 4) : Within F b d ↔ Plain F d := by
  refine ⟨fun h => ?_,fun h => h.within b⟩
  by_cases early : d ≤ 3
  · exact short early h
  by_cases four : d = 4
  · subst d
    have upper := (within_four.mp h).upper
    rw [show worst n = 0 by unfold worst; split <;> omega] at upper
    exact zero_iff.mp (within_four.mpr upper)
  obtain ⟨lin,inj⟩ := h.linear
  rcases dichotomy hn lin inj with easy | ⟨six,hard⟩
  · exact easy.mono (by omega)
  have lt : ¬ d ≤ 5 := fun le => hard b (h.mono le)
  exact six.mono (by omega)

/-- One target per positive feasible k simultaneously attains the
unrestricted depth step and the four-layer gate threshold. -/
theorem family (pos : 0 < k) (le : k ≤ worst n) :
    ∃ F : State (Fin n) → State (Fin n),
      (∀ b d, Within F b d ↔ 5 ≤ d ∨ (4 ≤ d ∧ k ≤ b)) ∧
      (∀ b g, FourCost F b g ↔ k ≤ b ∧ n + overhead k ≤ 2*g) := by
  obtain ⟨F,w,c⟩ := cap_family pos le
  refine ⟨F,fun b d => ?_,c⟩
  constructor
  · intro h
    by_cases late : 5 ≤ d
    · exact .inl late
    have low : ¬ d ≤ 3 :=
      fun t => Nat.not_le_of_lt pos ((w 0).mp (within_three.mp (h.mono t)).four_zero)
    exact .inr ⟨by omega,(w b).mp (within_four.mp (h.mono (by omega)))⟩
  rintro (t | ⟨t,h⟩)
  · exact (within_five.mpr (((w k).mpr le_rfl).five b)).mono t
  exact (within_four.mpr ((w b).mpr h)).mono t

/-- The horizon is an upper bound on the *choice* of deadline. Both
circuits are compared at that same chosen deadline. -/
theorem first (n b horizon : Nat) :
    (∃ (F : State (Fin n) → State (Fin n)) (d : Nat),
      d ≤ horizon ∧ Within F b d ∧ ¬ Plain F d) ↔
      5 ≤ n ∧ 1 ≤ b ∧ 4 ≤ horizon := by
  constructor
  · rintro ⟨F,d,t,h,no⟩
    have a : ¬ n ≤ 4 := fun le => no ((small le).mp h)
    have c : b ≠ 0 := fun eq => no (zero_iff.mp (eq ▸ h))
    have e : ¬ d ≤ 3 := fun le => no (short le h)
    omega
  rintro ⟨hn,hb,t⟩
  obtain ⟨F,w,_⟩ := family (by decide : 0 < 1) (one_le_worst.mpr hn)
  refine ⟨F,4,t,(w b 4).mpr (.inr ⟨le_rfl,hb⟩),fun h => ?_⟩
  have := (w 0 4).mp (h.within 0)
  omega

/-- Exact criterion for a strict advantage at some depth. -/
theorem minimum (n b : Nat) :
    (∃ (F : State (Fin n) → State (Fin n)) (d : Nat),
      Within F b d ∧ ¬ Within F 0 d) ↔ 5 ≤ n ∧ 1 ≤ b := by
  constructor
  · rintro ⟨F,d,h,no⟩
    obtain ⟨a,c,_⟩ := (first n b d).mp ⟨F,d,le_rfl,h,fun t => no (t.within 0)⟩
    exact ⟨a,c⟩
  rintro ⟨hn,hb⟩
  obtain ⟨F,d,_,h,no⟩ := (first n b 4).mpr ⟨hn,hb,le_rfl⟩
  exact ⟨F,d,h,fun t => no (zero_iff.mp t)⟩

end Q1Grover.Borrowed.Minimum
