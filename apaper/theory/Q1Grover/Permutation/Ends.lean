import Q1Grover.Permutation.Middle

/-! A swap extracted at an end can only meet another extracted swap
on both endpoints, and commutes with the reduced permutation. -/

namespace Q1Grover.Borrowed.Permutation
open Layer
variable {W : Type} {A B C D E : Layer W} {i j a c t : W} {q : Equiv.Perm W}

theorem Isolated.reverse (p : Isolated A B i a) : Isolated A B a i :=
  ⟨p.1.symm,p.2.2,p.2.1⟩

private theorem only_mate (p : Isolated A B i a) (n : j ≠ i) (u : row A B i j = true) :
    j = a := by
  rw [row,keep p.2.1.2] at u
  exact Adj.unique (.inr ((pulse_other n).mp u)) p.1

theorem Cut.pair (h : Cut A B C D E q) (p : Isolated A B i a) :
    q i = i ∨ q i = a := by
  by_cases n : q i = i
  · exact .inl n
  have w := (h.label i (q i)).mpr rfl
  right
  by_cases z : C.Target i
  · obtain ⟨j,g⟩ := z
    have e := w.2
    rw [post,keep (show ¬C.dual.Target i from not_source g)] at e
    exact only_mate p.dual n e
  have e := w.1
  rw [post,keep z] at e
  exact only_mate p n e

private theorem fixed_column (h : Cut A B C D E q) (f : q a = a) (i : W) :
    post A B C i a = row D E i a := by
  rw [h.front,show q.symm a = a by exact (congrArg q.symm f.symm).trans (q.symm_apply_apply _)]

private theorem different (p : Isolated A B i a) (n : j ≠ i) (u : j ≠ a) :
    row A B i j = false := Bool.eq_false_iff.mpr fun v => u (only_mate p n v)

private theorem receives (h : Cut A B C D E q) (p : Isolated A B i a)
    (r : Isolated D E i c) (n : a ≠ c) (fa : q a = a) (e : A.gate a i) :
    C.Target i := by
  by_contra no
  have z := fixed_column h fa i
  rw [different r (ne e) n,post,keep no,keep p.2.1.2,(pulse_other (ne e)).mpr e] at z
  contradiction

-- If the middle gate changes the mate from a to c, its control can
-- only be c. Reading the same gate backwards will force it to be a.
private theorem control (h : Cut A B C D E q) (p : Isolated A B i a)
    (r : Isolated D E i c) (n : a ≠ c) (fi : q i = i) (fc : q c = c)
    (e : A.gate a i) (f : D.gate c i) (g : C.gate t i) : t = c := by
  have nt : t ≠ a := by
    rintro rfl
    have v := fixed_column h fc i
    rw [post,hit g] at v
    change (row A B i c ^^ row A B t c) = row D E i c at v
    rw [different p (ne f) n.symm,row,keep p.2.2.2,ctrl e,pulse_ne n.symm,
      row,keep r.2.1.2,(pulse_other (ne f)).mpr f] at v
    contradiction
  have z := h.front i t
  rw [post,hit g] at z
  change (row A B i t ^^ row A B t t) = row D E i (q.symm t) at z
  rw [different p (ne g) nt,h.left.own,Bool.false_xor] at z
  have m : q.symm t ≠ i := fun w => ne g
    ((q.apply_symm_apply t).symm.trans ((congrArg q w).trans fi))
  have u := only_mate r m z.symm
  exact (q.apply_symm_apply t).symm.trans ((congrArg q u).trans fc)

private theorem shared_target (h : Cut A B C D E q) (rev : Cut D E C A B q)
    (p : Isolated A B i a) (r : Isolated D E i c) (n : a ≠ c)
    (fi : q i = i) (fa : q a = a) (fc : q c = c) (e : A.gate a i) : False := by
  obtain ⟨t,g⟩ := receives h p r n fa e
  rcases r.1 with f|f
  · obtain ⟨j,b⟩ := receives rev.dual r.dual p.dual n.symm fc f
    exact C.separate g b
  exact n ((control rev r p n.symm fi fa f e g).symm.trans (control h p r n fi fc e f g))

/-- Incompatible isolated mates cannot meet across a single layer. -/
theorem Cut.overlap (h : Cut A B C D E q) (rev : Cut D E C A B q)
    (p : Isolated A B i a) (r : Isolated D E i c) : a = c := by
  by_contra n
  have fi : q i = i := by
    rcases h.pair p with f|e
    · exact f
    rcases rev.pair r with f|g
    · exact f
    exact (n (e.symm.trans g)).elim
  have fix (u : W) (m : q u = u ∨ q u = i) : q u = u := by
    rcases m with a|a
    · exact a
    exact a.trans (q.injective (fi.trans a.symm))
  have fa := fix a (h.pair p.reverse)
  have fc := fix c (rev.pair r.reverse)
  rcases p.1 with e|e
  · exact shared_target h.dual rev.dual p.dual r.dual n fi fa fc e
  exact shared_target h rev p r n fi fa fc e

private theorem commutes {s t : Equiv.Perm W} (hs : Function.Involutive s)
    (ht : Function.Involutive t) (b : ∀ i, s i ≠ i → t i = i ∨ t i = s i) (i : W) :
    s (t i) = t (s i) := by
  by_cases e : s i = i
  · rw [e]
    by_contra n
    rcases b _ n with f|f
    · exact n (by rw [show t i = i from f.symm.trans (ht i),e])
    have z := (ht i).symm.trans f
    exact n (z.symm.trans (s.injective (e.trans z)))
  rcases b i e with f|f
  · rw [f]
    rcases b (s i) (fun z => e (s.injective z)) with u|u
    · exact u.symm
    exact (e (t.injective (u.trans ((hs i).trans f.symm)))).elim
  rw [f,hs i,← f,ht i]

/-- Recover the original permutation after restoring the two sets of
endpoint swaps. The three involutions commute pairwise. -/
theorem Cut.restore (h : Cut A B C D E q) (rev : Cut D E C A B q)
    {s t : Equiv.Perm W} (hs : Function.Involutive s) (ht : Function.Involutive t)
    (ms : Marks A B s) (mt : Marks D E t) :
    Function.Involutive (fun i => s (q (t i))) := by
  have sq := commutes hs h.involutive fun i n => h.pair (ms i n)
  have tq := commutes ht h.involutive fun i n => rev.pair (mt i n)
  have st := commutes hs ht fun i n => by
    by_cases e : t i = i
    · exact .inl e
    exact .inr (h.overlap rev (ms i n) (mt i e)).symm
  intro i
  change s (q (t (s (q (t i))))) = i
  rw [← st,← sq,hs _,tq,ht _,h.involutive]

end Q1Grover.Borrowed.Permutation
