import Q1Grover.Swap.Center
import Q1Grover.Permutation.Ends

/-! If the swap was extracted at one end, a third gate is required on
the same pair. A two-hop substitute would put both an ordinary signal
and a dual signal on the same outside wire in the middle layer. -/

namespace Q1Grover.Borrowed.Swap
open Layer Permutation
variable {W : Type} {A B C D E U : Layer W} {i j k : W} {s q : Equiv.Perm W}

-- Strengthen the existing semantic factorization with gate provenance.
structure Half (A B U : Layer W) (s : Equiv.Perm W) : Prop where
  reduced : Permutation.Reduced A U
  involutive : Function.Involutive s
  marks : Marks A U s
  factor : ∀ x, B.act (A.act x) = U.act (A.act (x ∘ s))

theorem reduce (A B : Layer W) : ∃ U s, Half A B U s := by
  obtain ⟨U,s,r,h,m,f⟩ := strip A B
  exact ⟨U,s,r,h,m,f⟩

theorem Half.retained (h : Half A B U s) (g : U.gate i j) : B.gate i j := by
  have fi : s i = i := by
    by_contra e
    exact (h.marks i e).2.1.1 ⟨j,g⟩
  have zero (k) (m : s k ≠ k) : A.act (pulse i) k = false := by
    have n : i ≠ k := fun a => m (a ▸ fi)
    apply Bool.eq_false_iff.mpr
    intro e
    have u := (h.marks k m).1.unique (.inr ((pulse_other n).mp e))
    exact n (s.injective (fi.trans u.symm))
  have same : A.act (pulse i) ∘ s = A.act (pulse i) := by
    funext k
    by_cases e : s k = k
    · rw [Function.comp_apply,e]
    exact (zero (s k) (fun v => e (s.injective v))).trans (zero k e).symm
  have f := h.factor (A.act (pulse i))
  rw [same,inv] at f
  exact (pulse_other (ne g)).mp (by rw [f]; exact (pulse_other (ne g)).mpr g)

theorem Half.turn (h : Half A B U s) (e : s i = j) (a : A.gate i j) :
    B.gate j i := by
  have t := h.marks i (fun z => ne a (z.symm.trans e))
  have f := congrFun (h.factor (pulse i)) i
  rw [keep t.2.1.2,ctrl a,Function.comp_apply,e,pulse_ne (ne a)] at f
  by_cases u : B.Target i
  · obtain ⟨k,b⟩ := u
    rw [hit b,pulse_own] at f
    have y : A.act (pulse i) k = true := by
      cases z : A.act (pulse i) k
      · rw [z] at f; contradiction
      rfl
    exact (A.out_eq ((pulse_other (ne b).symm).mp y) a) ▸ b
  rw [keep u,pulse_own] at f
  contradiction

private theorem outside (p : Isolated A B i j) (x : i ≠ k) (y : j ≠ k) :
    row A B k i = false := by
  have first (l) (r : i ≠ l) (s : j ≠ l) : A.act (pulse i) l = false :=
    Bool.eq_false_iff.mpr fun e => s (p.1.unique (.inl ((pulse_other r).mp e)))
  by_cases t : B.Target k
  · obtain ⟨l,g⟩ := t
    have a : i ≠ l := by rintro rfl; exact p.2.1.1 ⟨_,g⟩
    have b : j ≠ l := by rintro rfl; exact p.2.2.1 ⟨_,g⟩
    rw [row,hit g,first k x y,first l a b]
    rfl
  rw [row,keep t,first k x y]

private theorem enters (h : Cut A B C D E q) (p : Isolated A B i j) (f : q i = i)
    (x : i ≠ k) (y : j ≠ k) (r : row D E k i = true) : C.Target k := by
  by_contra t
  have z := h.front k (q i)
  rw [q.symm_apply_apply,r,f,post,keep t] at z
  exact Bool.false_ne_true ((outside p x y).symm.trans z)

/-- The remaining single gate of an extracted transposition, with both
labels fixed in the reduced problem, must occur again in the last three
layers, in the same direction. -/
theorem complete (h : Cut A B C D E q) (p : Isolated A B i j)
    (a : A.gate i j) (f : q i = i) (g : q j = j) :
    C.gate i j ∨ D.gate i j ∨ E.gate i j := by
  by_cases c : C.gate i j
  · exact .inl c
  have r : row D E j i = true := by
    have v := h.front j (q i)
    rw [q.symm_apply_apply,f] at v
    rw [← v,post]
    have w : B.act (A.act (pulse i)) j = true := by
      rw [keep p.2.2.2]
      exact (pulse_other (ne a)).mpr a
    by_cases t : C.Target j
    · obtain ⟨l,u⟩ := t
      have x : i ≠ l := by rintro rfl; exact c u
      have z := outside p x (ne u).symm
      rw [hit u,w,show B.act (A.act (pulse i)) l = false from z]
      rfl
    rw [keep t,w]
  rcases direct_or_path (ne a) r with b | b | ⟨k,d,e⟩
  · exact .inr (.inl b)
  · exact .inr (.inr b)
  have t := enters h p f (ne d) (ne e).symm (by
    rw [row,ctrl e]
    exact (pulse_other (ne d)).mpr d)
  have u := enters h.dual p.reverse.dual g (ne e).symm (ne d) (by
    have z : D.dual.act (pulse j) k = false :=
      Bool.eq_false_iff.mpr fun w => D.separate d ((pulse_other (ne e).symm).mp w)
    rw [row,hit (show E.dual.gate j k from e),z,pulse_own]
    rfl)
  obtain ⟨_,v⟩ := t
  exact (not_source v u).elim

end Q1Grover.Borrowed.Swap
