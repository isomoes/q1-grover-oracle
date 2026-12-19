import Q1Grover.Minimum.Deadline
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Known upper bounds from P68: parallel swaps for an involution,
and two rounds of parallel swaps for an arbitrary wire permutation. -/

namespace Q1Grover.Borrowed.Permutation

variable {n : Nat}

theorem three (p : Equiv.Perm (Fin n)) (h : Function.Involutive p) :
    Minimum.Plain (fun x => x ∘ p) 3 := by
  let A : Layer (Fin n) := {
    gate := fun i j => p i = j ∧ i < j
    out_eq := fun f g => f.1.symm.trans g.1
    in_eq := fun f g => p.injective (f.1.trans g.1.symm)
    separate := by
      rintro i j k ⟨rfl, lt⟩ ⟨rfl, gt⟩
      rw [h i] at gt
      exact lt_asymm lt gt }
  refine ⟨[A, A.dual, A], le_rfl, fun x => funext fun i => ?_⟩
  change A.act (A.dual.act (A.act x)) i = x (p i)
  rcases lt_trichotomy i (p i) with lt | eq | gt
  · have f : A.gate i (p i) := ⟨rfl, lt⟩
    have g : A.dual.gate (p i) i := f
    rw [Layer.ctrl f, Layer.hit g, Layer.ctrl f, Layer.hit f]
    cases x i <;> cases x (p i) <;> rfl
  · have a : ¬ A.Target i := by
      rintro ⟨j, e, lt⟩
      exact lt.ne (p.injective (e.trans eq))
    have b : ¬ A.dual.Target i := by
      rintro ⟨j, e, lt⟩
      exact lt.ne (eq.trans e)
    rw [Layer.keep a, Layer.keep b, Layer.keep a, ← eq]
  · have f : A.gate (p i) i := ⟨h i, gt⟩
    have g : A.dual.gate i (p i) := f
    rw [Layer.hit f, Layer.ctrl g, Layer.hit g, Layer.hit f, Layer.ctrl f]
    cases x i <;> cases x (p i) <;> rfl

-- Reflect each cycle about a representative chosen on the quotient.
private theorem reflection (p : Equiv.Perm (Fin n)) :
    ∃ r : Equiv.Perm (Fin n), Function.Involutive r ∧ ∀ x, r (p (r x)) = p⁻¹ x := by
  let q := Quotient.mk (Equiv.Perm.SameCycle.setoid p)
  let c := fun x => (q x).out
  have orbit (x) : p.SameCycle (c x) x := Quotient.exact (q x).out_eq
  choose k hk using fun x => (show ∃ i : ℤ, (p ^ i) (c x) = x from orbit x)
  let r := fun x => (p ^ (-k x)) (c x)
  have reflect (x) (i : ℤ) : r ((p ^ i) (c x)) = (p ^ (-i)) (c x) := by
    let y := (p ^ i) (c x)
    have same : q x = q y := Quotient.sound ((orbit x).symm.trans ⟨i, rfl⟩)
    have e : c y = c x := congrArg Quotient.out same.symm
    have t := hk y
    rw [e] at t
    change (p ^ (-k y)) (c y) = _
    rw [e]
    apply (p ^ (i + k y)).injective
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
      show i + k y + -k y = i by omega, show i + k y + -i = k y by omega]
    exact t.symm
  have inv : Function.Involutive r := by
    intro x
    change r ((p ^ (-k x)) (c x)) = x
    rw [reflect, neg_neg, hk]
  refine ⟨⟨r, r, inv, inv⟩, inv, fun x => ?_⟩
  change r (p ((p ^ (-k x)) (c x))) = p⁻¹ x
  rw [← Equiv.Perm.mul_apply, ← zpow_one_add, reflect,
    show -(1 + -k x) = -1 + k x by omega, zpow_add, Equiv.Perm.mul_apply, hk, zpow_neg_one]

theorem six (p : Equiv.Perm (Fin n)) : Minimum.Plain (fun x => x ∘ p) 6 := by
  obtain ⟨r, hr, rev⟩ := reflection p
  have hp : Function.Involutive (p * r) := by
    intro x
    change p (r (p (r x))) = x
    rw [rev]
    exact p.apply_symm_apply x
  obtain ⟨a, ha, ea⟩ := three (p * r) hp
  obtain ⟨b, hb, eb⟩ := three r hr
  refine ⟨a ++ b, by rw [List.length_append]; omega, fun x => ?_⟩
  unfold Minimum.applyLayers at *
  rw [List.foldl_append, ea, eb]
  funext i
  change x (p (r (r i))) = x (p i)
  rw [hr i]

end Q1Grover.Borrowed.Permutation
