import Q1Grover.Permutation.Label

/-! With common supports as in Bu, Fan and Joo, Lemma 4.8, the changes at the
two endpoints of a CNOT coincide. At a cut with singleton labels this forces
each move to use the edge of the middle matching itself. -/

namespace Q1Grover.Borrowed.Swap
open Layer Permutation
variable {W : Type} {A B C D E : Layer W} {i j k : W} {q : Equiv.Perm W}

/-- Equality of the two changes, entry by entry, without a depth or
permutation assumption on the incoming states. -/
theorem equal_change (g : C.gate i j) (x y : State W) :
    ((C.act x i && C.dual.act y i) ^^ (x i && y i)) =
      ((C.act x j && C.dual.act y j) ^^ (x j && y j)) := by
  have f : C.dual.gate j i := g
  rw [ctrl g,hit f,hit g,ctrl f]
  exact (by decide : ∀ a b c d : Bool,
    ((a && (b ^^ d)) ^^ (a && b)) = (((c ^^ a) && d) ^^ (c && d))) _ _ _ _

private theorem off {a b : Bool} (h : a = true ∧ b = true ↔ k = i) (n : k ≠ i) :
    (a && b) = false :=
  Bool.eq_false_iff.mpr fun e => n (h.mp (Bool.and_eq_true _ _ |>.mp e))

private theorem moved (h : Cut A B C D E q) (g : C.gate i j) (m : q i ≠ i) :
    q i = j := by
  by_contra n
  have t := equal_change g (B.act (A.act (pulse (q i))))
    (B.dual.act (A.dual.act (pulse (q i))))
  change ((post A B C i (q i) && post A.dual B.dual C.dual i (q i)) ^^
    (row A B i (q i) && row A.dual B.dual i (q i))) =
    ((post A B C j (q i) && post A.dual B.dual C.dual j (q i)) ^^
    (row A B j (q i) && row A.dual B.dual j (q i))) at t
  obtain ⟨a,b⟩ := (h.label i _).mpr rfl
  rw [off (h.left.label i _) m, off (h.left.label j _) n,
    off (h.label j _) (fun e => ne g (q.injective e)),a,b] at t
  contradiction

/-- The reduced permutation only uses transpositions on actual middle edges. -/
theorem center (h : Cut A B C D E q) (m : q i ≠ i) : Adj C i (q i) := by
  by_cases a : C.Source i
  · obtain ⟨j,g⟩ := a
    rw [moved h g m]
    exact .inl g
  by_cases b : C.Target i
  · obtain ⟨j,g⟩ := b
    rw [moved h.dual g m]
    exact .inr g
  have w := (h.label i (q i)).mpr rfl
  unfold post at w
  rw [keep b,keep (show ¬C.dual.Target i from a)] at w
  exact (m ((h.left.label i _).mp w)).elim

theorem center_involutive (h : Cut A B C D E q) : Function.Involutive q := by
  intro i
  by_cases m : q i = i
  · rw [m,m]
  exact (center h (fun e => m (q.injective e))).unique (center h m).symm

-- A nonzero signal across two layers has a direct edge or a temporal path.
theorem direct_or_path (n : i ≠ j) (e : row A B j i = true) :
    A.gate i j ∨ B.gate i j ∨ ∃ k, A.gate i k ∧ B.gate k j := by
  by_cases a : A.gate i j
  · exact .inl a
  have z := Bool.eq_false_iff.mpr fun u => a ((pulse_other n).mp u)
  by_cases t : B.Target j
  · obtain ⟨k,b⟩ := t
    by_cases d : i = k
    · subst k
      exact .inr (.inl b)
    rw [row,hit b,z,Bool.false_xor] at e
    exact .inr (.inr ⟨k,(pulse_other d).mp e,b⟩)
  rw [row,keep t,z] at e
  contradiction

-- For a two-edge path j → k → i, the intermediate column k occurs in
-- both the ordinary row i and the dual row j.
private theorem via (a : A.gate j k) (b : B.gate k i) :
    row A B i k = true := by
  rw [row,pulse_fixed (not_source a)]
  exact (pulse_other (ne b)).mpr b

/-- An exchanged middle edge must be preceded by a direct reverse gate.
Apply the same result backwards to obtain the third gate. -/
theorem flank (h : Cut A B C D E q) (g : C.gate i j) (a : q i = j) :
    A.gate j i ∨ B.gate j i := by
  have u := ((h.label i j).mpr a.symm).1
  rw [post,ctrl g] at u
  rcases direct_or_path (ne g).symm u with v | v | ⟨k,r,s⟩
  · exact .inl v
  · exact .inr v
  have f := via r s
  have d : row A.dual B.dual j k = true := by
    have b : ¬ B.dual.Target j ∨ B.dual.Target j := Classical.em _ |>.symm
    rcases b with t | ⟨l,t⟩
    · rw [row,keep t]
      exact (pulse_other (ne r).symm).mpr r
    have kl : k ≠ l := by
      rintro rfl
      exact B.separate t s
    have z : A.dual.act (pulse k) l = false := Bool.eq_false_iff.mpr fun w =>
      ne t (A.dual.out_eq ((pulse_other kl).mp w) r)
    rw [row,hit t,z,Bool.xor_false]
    exact (pulse_other (ne r).symm).mpr r
  have z : row A.dual B.dual i k = false :=
    Bool.eq_false_iff.mpr fun w => ne s ((h.left.label i k).mp ⟨f,w⟩)
  have e : k = q i := by
    apply (h.label i k).mp
    constructor
    · rw [post,ctrl g]
      exact f
    rw [post,hit (show C.dual.gate j i from g)]
    change (row A.dual B.dual i k ^^ row A.dual B.dual j k) = true
    rw [z,d]
    rfl
  exact (ne r (a.symm.trans e.symm)).elim

end Q1Grover.Borrowed.Swap
