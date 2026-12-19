import Q1Grover.BorrowedTrace

/-! Project the two halves onto the data wires, working forward from the
input and backward from the output. Each active relay leaves one extra CNOT. -/

namespace Q1Grover.Borrowed

open Layer

variable {W : Type} {D : W → Prop} {L U V R : Layer W}
  {i j a : W} {s t : State W}

/-- A two-step path from data through a borrowed wire and back to data. -/
def Via (D : W → Prop) (L U : Layer W) (i j : W) :=
  D i ∧ D j ∧ ∃ a, ¬D a ∧ L.gate i a ∧ U.gate a j

def extra (h : Shape D L U V R) : Layer W where
  gate := Via D L U
  out_eq := by
    rintro i j k ⟨_, _, a, _, f, g⟩ ⟨_, _, b, _, t, u⟩
    obtain rfl := L.out_eq f t
    exact U.out_eq g u
  in_eq := by
    rintro i j k ⟨_, _, a, _, f, g⟩ ⟨_, _, b, _, t, u⟩
    obtain rfl := U.in_eq g u
    exact L.in_eq f t
  separate := by
    rintro i j k ⟨_, _, a, _, _, g⟩ ⟨_, _, b, hb, t, u⟩
    exact (h hb t u).2.2.1 ⟨a,g⟩

theorem extra_only (h : Shape D L U V R) : Only D (extra h) :=
  fun _ _ g => ⟨g.1, g.2.1⟩

theorem restrict_idle_src (f : L.gate i a) (ha : ¬D a) : (L.restrict D).Idle i := by
  constructor
  · rintro ⟨j,h⟩
    exact ha ((L.out_eq h.1 f) ▸ h.2.2)
  · rintro ⟨_,h⟩
    exact L.separate h.1 f

theorem restrict_idle_dst (f : L.gate a j) (ha : ¬D a) : (L.restrict D).Idle j := by
  constructor
  · rintro ⟨_,h⟩
    exact L.separate f h.1
  · rintro ⟨i,h⟩
    exact ha ((L.in_eq h.1 f) ▸ h.2.1)

theorem extra_free {h : Shape D L U V R} (e : (extra h).gate i j) :
    (V.restrict D).Idle i ∧ (U.restrict D).Idle j := by
  obtain ⟨_, _, a, ha, f, g⟩ := e
  exact ⟨restrict_idle_src (h ha f g).1 ha, restrict_idle_dst g ha⟩

/-- Disjoint source and target roles, including between the two orientations. -/
theorem no_cross {h : Shape D L U V R} {k : Shape D R V U L}
    {r : W} (e : (extra h).gate i j) (g : (extra k).gate j r) : False := by
  obtain ⟨_, _, _, _, _, v⟩ := e
  obtain ⟨_, _, _, hb, t, u⟩ := g
  exact U.separate v (k hb t u).1

private theorem no_extra (h : Shape D L U V R) (hj : ¬U.Target j) :
    ¬(extra h).Target j := by
  rintro ⟨_, _, _, _, _, _, g⟩
  exact hj ⟨_,g⟩

private theorem untouched (hs : Clean D s) (ha : ¬D a)
    (none : ¬∃ i, D i ∧ L.gate i a) : L.act s a = false := by
  by_cases ht : L.Target a
  · obtain ⟨k,f⟩ := ht
    have hk : ¬ D k := fun d => none ⟨k,d,f⟩
    rw [hit f, hs _ ha, hs _ hk]
    rfl
  rw [keep ht, hs _ ha]

theorem half (h : Shape D L U V R) (hs : Clean D s) :
    Agree D (U.act (L.act s))
      ((extra h).act ((U.restrict D).act ((L.restrict D).act s))) := by
  have same := L.restrict_agree hs
  intro j hj
  by_cases ht : U.Target j
  · obtain ⟨a,g⟩ := ht
    rw [hit g]
    by_cases ha : D a
    · have no : ¬(extra h).Target j := by
        rintro ⟨_,_,_,b,hb,_,t⟩
        exact hb ((U.in_eq g t) ▸ ha)
      have du : (U.restrict D).gate a j := ⟨g,ha,hj⟩
      rw [keep no, hit du, same _ hj, same _ ha]
    have idle := (restrict_idle_dst g ha).2
    by_cases ex : ∃ i, D i ∧ L.gate i a
    · obtain ⟨i,hi,f⟩ := ex
      have path : (extra h).gate i j := ⟨hi,hj,a,ha,f,g⟩
      have no : ¬(U.restrict D).Target i :=
        fun ⟨_, u⟩ => (h ha f g).2.2.1 ⟨_, u.1⟩
      rw [hit path, keep idle, keep no, keep (restrict_idle_src f ha).2,
          same _ hj, hit f, hs _ ha]
      simp
    · have no : ¬(extra h).Target j := by
        rintro ⟨i,hi,_,b,_,f,t⟩
        exact ex ⟨i,hi,(U.in_eq t g) ▸ f⟩
      rw [keep no, keep idle, same _ hj, untouched hs ha ex]
      simp
  have no : ¬(U.restrict D).Target j := fun ⟨_,g⟩ => ht ⟨_,g.1⟩
  rw [keep (no_extra h ht), keep ht, keep no, same _ hj]

theorem Agree.symm (h : Agree D s t) : Agree D t s := fun i hi => (h i hi).symm

theorem Agree.trans {u : State W} (h : Agree D s t) (g : Agree D t u) : Agree D s u :=
  fun i hi => (h i hi).trans (g i hi)

/-- Two extra matchings, one for each time orientation, suffice in the middle. -/
theorem project (h : Shape D L U V R) (k : Shape D R V U L)
    (hr : Restores D (run L U V R)) (hi : Independent D (run L U V R)) (s : State W) :
    run L U V R s = (R.restrict D).act ((V.restrict D).act ((extra k).act
      ((extra h).act ((U.restrict D).act ((L.restrict D).act s))))) := by
  classical
  let x : State W := fun i => if D i then s i else false
  have hx : Clean D x := fun i z => by simp [x, z]
  have same : Agree D x s := fun i d => by simp [x, d]
  have hy : Clean D (run L U V R x) := fun i a => (hr x i a).trans (hx i a)
  have back := half k hy
  simp only [run, inv] at back
  have front := (half h hx).trans ((extra_only h).agree
    ((restrict_only D U).agree ((restrict_only D L).agree same)))
  have cut := (extra_only k).agree (back.symm.trans front)
  have fin := (restrict_only D R).agree ((restrict_only D V).agree cut)
  simp only [inv] at fin
  funext j
  by_cases dj : D j
  · exact ((hi same).symm.trans fin) j dj
  rw [hr _ _ dj, (restrict_only D R).outside dj, (restrict_only D V).outside dj,
      (extra_only k).outside dj, (extra_only h).outside dj,
      (restrict_only D U).outside dj, (restrict_only D L).outside dj]

end Q1Grover.Borrowed
