import Q1Grover.Permutation.Label

/-! Follow a moving label across the middle matching. An off-diagonal
entry either has a reciprocal dual entry or uses a two-edge path. In
the latter case it is the intermediate vertex that swaps labels. -/

namespace Q1Grover.Borrowed.Permutation
open Layer
variable {W : Type} {A B C D E : Layer W} {i j k : W} {q : Equiv.Perm W}

private theorem first_edge (a : A.gate j i) (b : ¬B.gate j i) :
    row A B i j = true := by
  have hj := (pulse_other (ne a)).mpr a
  unfold row
  by_cases t : B.Target i
  · obtain ⟨k,g⟩ := t
    have n : j ≠ k := fun e => b (e ▸ g)
    have zero : A.act (pulse j) k = false := Bool.eq_false_iff.mpr fun h =>
      ne g (A.out_eq ((pulse_other n).mp h) a)
    rw [hit g,hj,zero]
    rfl
  rw [keep t,hj]

private theorem last_edge (a : ¬A.gate j i) (b : B.gate j i) :
    row A B i j = true := by
  have zero : A.act (pulse j) i = false :=
    Bool.eq_false_iff.mpr fun h => a ((pulse_other (ne b)).mp h)
  rw [row, hit b, zero, pulse_own]
  rfl

private theorem reciprocal_or_path (n : j ≠ i) (h : row A B i j = true) :
    row A.dual B.dual j i = true ∨ ∃ k, A.gate j k ∧ B.gate k i := by
  by_cases a : A.gate j i
  · left
    apply first_edge (show A.dual.gate i j from a)
    intro b
    rw [row,hit (show B.gate j i from b),(pulse_other n).mpr a,pulse_own] at h
    contradiction
  have zero : A.act (pulse j) i = false :=
    Bool.eq_false_iff.mpr fun u => a ((pulse_other n).mp u)
  by_cases t : B.Target i
  · obtain ⟨k,b⟩ := t
    by_cases e : j = k
    · subst k
      exact .inl (last_edge (A := A.dual) a b)
    rw [row,hit b,zero,Bool.false_xor] at h
    exact .inr ⟨k,(pulse_other e).mp h,b⟩
  rw [row, keep t, zero] at h
  contradiction

theorem Cut.changed (h : Cut A B C D E q) (g : C.gate i j) (m : q i ≠ i) :
    row A.dual B.dual j i = true := by
  by_contra e
  apply m
  symm
  apply (h.label i i).mp
  constructor
  · rw [post,ctrl g]
    exact h.left.own i
  rw [post, hit (show C.dual.gate j i from g)]
  change (row A.dual B.dual i i ^^ row A.dual B.dual j i) = true
  rw [h.left.dual.own,Bool.eq_false_iff.mpr e]
  rfl

private theorem transfer (h : Cut A B C D E q) (g : C.gate i j) (n : k ≠ i)
    (u : row A B i k = true) (v : row A.dual B.dual j k = true) : q i = k := by
  have z : row A.dual B.dual i k = false :=
    Bool.eq_false_iff.mpr fun t => n ((h.left.label i k).mp ⟨u,t⟩)
  symm
  apply (h.label i k).mp
  constructor
  · rw [post,ctrl g]
    exact u
  rw [post,hit (show C.dual.gate j i from g)]
  change (row A.dual B.dual i k ^^ row A.dual B.dual j k) = true
  rw [z,v]
  rfl

private theorem via (h : Cut A B C D E q) (g : C.gate i j)
    (a : A.gate k i) (b : B.gate j k) : q i = k ∧ q k = i := by
  have u := first_edge a (show ¬ B.gate k i from fun e => B.separate b e)
  have v := last_edge (show ¬ A.dual.gate k j from fun e => A.separate e a)
    (show B.dual.gate k j from b)
  have ik := transfer h g (ne a) u v
  have m : q k ≠ k := fun e => ne a (q.injective (e.trans ik.symm))
  have no : ¬ C.Source k := by
    rintro ⟨t,w⟩
    have z := h.changed w m
    rw [row,pulse_fixed (show ¬ A.dual.Source k from not_target a)] at z
    have e : B.gate t k := (pulse_other (ne w)).mp z
    cases B.in_eq e b
    exact ne a (C.in_eq w g)
  have z := ((h.label k (q k)).mpr rfl).2
  rw [post,keep (show ¬ C.dual.Target k from no),
    keep (show ¬ B.dual.Target k from not_source b)] at z
  exact ⟨ik,A.out_eq ((pulse_other m).mp z) a⟩

private theorem moved_control (h : Cut A B C D E q) (g : C.gate i j) (m : q i ≠ i) :
    q (q i) = i := by
  have v := h.changed g m
  rcases reciprocal_or_path (ne g) v with u|⟨k,a,b⟩
  · rw [transfer h g (ne g).symm u (h.left.dual.own j)]
    exact transfer h.dual g (ne g) v (h.left.own i)
  obtain ⟨e,f⟩ := via h g a b
  rw [e,f]

/-- Only a transposition can move a label in the reduced circuit. -/
theorem Cut.involutive (h : Cut A B C D E q) : Function.Involutive q := by
  intro i
  by_cases m : q i = i
  · rw [m,m]
  by_cases a : C.Source i
  · obtain ⟨j,g⟩ := a
    exact moved_control h g m
  by_cases b : C.Target i
  · obtain ⟨j,g⟩ := b
    exact moved_control h.dual g m
  have w := (h.label i (q i)).mpr rfl
  unfold post at w
  rw [keep b,keep (show ¬C.dual.Target i from a)] at w
  exact (m ((h.left.label i _).mp w)).elim

end Q1Grover.Borrowed.Permutation
