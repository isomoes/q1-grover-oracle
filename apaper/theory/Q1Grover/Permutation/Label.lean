import Q1Grover.Permutation.Strip

/-! The common support of a row and its dual identifies the wire.
After one central matching, the same test reads the output permutation. -/

namespace Q1Grover.Borrowed.Permutation
open Layer
variable {W : Type} {A B C D E : Layer W} {i j k : W} {q : Equiv.Perm W}

noncomputable def row (A B : Layer W) (i j : W) := B.act (A.act (pulse j)) i
noncomputable def post (A B C : Layer W) (i j : W) :=
  C.act (B.act (A.act (pulse j))) i

theorem Reduced.own (r : Reduced A B) (i : W) : row A B i i = true := by
  unfold row
  by_cases t : B.Target i
  · obtain ⟨j,h⟩ := t
    have e : A.act (pulse i) j = false :=
      Bool.eq_false_iff.mpr fun u => r ((pulse_other (ne h).symm).mp u) h
    rw [hit h,pulse_own,e]
    rfl
  rw [keep t,pulse_own]

private theorem single (r : Reduced A B) (t : ¬B.Target i) (n : j ≠ i)
    (a : row A B i j = true) (b : row A.dual B.dual i j = true) : False := by
  rw [row,keep t] at a
  have g := (pulse_other n).mp a
  rw [row,pulse_fixed (show ¬A.dual.Source j from not_target g)] at b
  exact r g ((pulse_other n).mp b)

theorem Reduced.label (r : Reduced A B) (i j : W) :
    row A B i j = true ∧ row A.dual B.dual i j = true ↔ j = i := by
  constructor
  · rintro ⟨a,b⟩
    by_contra n
    by_cases t : B.Target i
    · obtain ⟨k,g⟩ := t
      exact single r.dual (not_source g) n b a
    exact single r t n a b
  rintro rfl
  exact ⟨r.own _,r.dual.own _⟩

def Meets (A B C D E : Layer W) (q : Equiv.Perm W) :=
  ∀ x, C.act (B.act (A.act x)) = E.act (D.act (x ∘ q))

theorem Meets.reverse (m : Meets A B C D E q) : Meets D E C A B q.symm := by
  intro x
  have e := m (x ∘ q.symm)
  rw [show (x ∘ q.symm) ∘ q = x by funext i; simp] at e
  rw [← e,Layer.inv]

/-- The middle cut agrees on every data pulse and on its dual.
The dual equality only needs the linear form reading one coordinate. -/
structure Cut (A B C D E : Layer W) (q : Equiv.Perm W) : Prop where
  left : Reduced A B
  right : Reduced D E
  front : ∀ i j, post A B C i j = row D E i (q.symm j)
  back : ∀ i j, post A.dual B.dual C.dual i j = row D.dual E.dual i (q.symm j)

private theorem dual_eq (m : Meets A B C D E q) (j : W) :
    C.dual.act (B.dual.act (A.dual.act (pulse j))) =
      E.dual.act (D.dual.act (pulse (q.symm j))) := by
  let f : State W → Bool := fun s => s j
  have hf : LinearBit f := fun _ _ => rfl
  have pulse_f : f ∘ pulse = pulse j := by
    funext i
    by_cases h : i = j
    · subst i; rfl
    exact (pulse_ne h).trans (pulse_ne (Ne.symm h)).symm
  have rev (x) : A.act (B.act (C.act (E.act (D.act x)))) = x ∘ q.symm := by
    rw [m.reverse,Layer.inv,Layer.inv]
  have tr : D.dual.act (E.dual.act (C.dual.act (B.dual.act (A.dual.act (pulse j))))) =
      pulse (q.symm j) := by
    rw [← pulse_f, A.dual_coeff hf, B.dual_coeff (hf.pre A),
      C.dual_coeff ((hf.pre A).pre B), E.dual_coeff (((hf.pre A).pre B).pre C),
      D.dual_coeff ((((hf.pre A).pre B).pre C).pre E)]
    funext i
    change A.act (B.act (C.act (E.act (D.act (pulse i))))) j = _
    rw [rev,Function.comp_apply]
    by_cases h : i = q.symm j
    · subst i; rfl
    exact (pulse_ne h).trans (pulse_ne (Ne.symm h)).symm
  rw [← tr,Layer.inv,Layer.inv]

theorem Meets.cut (m : Meets A B C D E q) (r : Reduced A B) (s : Reduced D E) :
    Cut A B C D E q := by
  refine ⟨r,s,?_,fun i j => congrFun (dual_eq m j) i⟩
  intro i j
  have e : pulse j ∘ q = pulse (q.symm j) := by
    funext k
    by_cases h : q k = j
    · subst j; simp
    exact (pulse_ne (Ne.symm h)).trans
      (pulse_ne fun a => h (by rw [← a,q.apply_symm_apply])).symm
  rw [post,m,e]
  rfl

theorem Cut.dual (h : Cut A B C D E q) : Cut A.dual B.dual C.dual D.dual E.dual q :=
  ⟨h.left.dual,h.right.dual,h.back,h.front⟩

theorem Cut.label (h : Cut A B C D E q) (i j : W) :
    post A B C i j = true ∧ post A.dual B.dual C.dual i j = true ↔ j = q i := by
  rw [h.front,h.back,h.right.label]
  constructor
  · intro e
    rw [← e,q.apply_symm_apply]
  rintro rfl
  exact q.symm_apply_apply i

end Q1Grover.Borrowed.Permutation
