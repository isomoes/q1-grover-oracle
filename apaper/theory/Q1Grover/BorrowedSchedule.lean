import Q1Grover.BorrowedReduction

/-! Schedule the two extra matchings in three slots together with the two
middle data layers. All reverse paths occupy the new middle slot. -/

namespace Q1Grover.Borrowed

variable {W : Type} {D : W → Prop} {L U V R : Layer W}
  {i j k : W} {s : State W}

namespace Layer

def Apart (L R : Layer W) := ∀ ⦃i j⦄, R.gate i j → L.Idle i ∧ L.Idle j

theorem Apart.symm (h : L.Apart R) : R.Apart L := by
  intro i j g
  exact ⟨⟨fun ⟨_,t⟩ => (h t).1.1 ⟨_,g⟩,fun ⟨_,t⟩ => (h t).2.1 ⟨_,g⟩⟩,
         ⟨fun ⟨_,t⟩ => (h t).1.2 ⟨_,g⟩,fun ⟨_,t⟩ => (h t).2.2 ⟨_,g⟩⟩⟩

def join (L R : Layer W) (h : L.Apart R) : Layer W where
  gate i j := L.gate i j ∨ R.gate i j
  out_eq := by
    rintro i j k (g | g) (t | t)
    · exact L.out_eq g t
    · exact ((h t).1.1 ⟨_,g⟩).elim
    · exact ((h g).1.1 ⟨_,t⟩).elim
    · exact R.out_eq g t
  in_eq := by
    rintro i j k (g | g) (t | t)
    · exact L.in_eq g t
    · exact ((h t).2.2 ⟨_,g⟩).elim
    · exact ((h g).2.2 ⟨_,t⟩).elim
    · exact R.in_eq g t
  separate := by
    rintro i j k (g | g) (t | t)
    · exact L.separate g t
    · exact (h t).1.2 ⟨_,g⟩
    · exact (h g).2.1 ⟨_,t⟩
    · exact R.separate g t

theorem join_act (h : L.Apart R) (s : State W) :
    (L.join R h).act s = R.act (L.act s) := by
  funext j
  by_cases hr : R.Target j
  · obtain ⟨i,g⟩ := hr
    have u : (L.join R h).gate i j := Or.inr g
    rw [hit u, hit g, keep (h g).2.2, keep (h g).1.2]
  rw [keep hr]
  by_cases hl : L.Target j
  · obtain ⟨i,g⟩ := hl
    have u : (L.join R h).gate i j := Or.inl g
    rw [hit u, hit g]
  have none : ¬(L.join R h).Target j := by
    rintro ⟨_,g|g⟩
    · exact hl ⟨_,g⟩
    · exact hr ⟨_,g⟩
  rw [keep none, keep hl]

theorem Only.join {h : L.Apart R} (g : Only D L) (t : Only D R) :
    Only D (L.join R h) := by
  rintro i j (e|e)
  · exact g e
  · exact t e

theorem Only.filter (h : Only D L) (P : W → W → Prop) : Only D (L.filter P) :=
  fun _ _ g => h g.1

theorem split_act (L : Layer W) (P : W → W → Prop) (s : State W) :
    L.act s = (L.filter fun i j => ¬P i j).act ((L.filter P).act s) := by
  let X := L.filter P
  let Y := L.filter fun i j => ¬P i j
  have hx : X.Apart Y := by
    rintro i j ⟨g,n⟩
    constructor
    · constructor
      · rintro ⟨k,t,u⟩
        exact n ((L.out_eq t g) ▸ u)
      · rintro ⟨_,t,_⟩; exact L.separate t g
    · constructor
      · rintro ⟨_,t,_⟩; exact L.separate g t
      · rintro ⟨k,t,u⟩
        exact n ((L.in_eq t g) ▸ u)
  have e : L = X.join Y hx := by
    have gates : L.gate = (X.join Y hx).gate := by
      funext i j
      apply propext
      change L.gate i j ↔ (L.gate i j ∧ P i j) ∨ (L.gate i j ∧ ¬P i j)
      exact ⟨fun g => (Classical.em (P i j)).imp (And.intro g) (And.intro g),
        fun h => h.elim And.left And.left⟩
    generalize X.join Y hx = M at gates ⊢
    cases L; cases M
    simp_all
  exact (congrArg (fun l : Layer W => l.act s) e).trans (join_act hx s)

theorem commute (lr : ∀ ⦃i j k⦄, L.gate i j → R.gate j k → False)
    (rl : ∀ ⦃i j k⦄, R.gate i j → L.gate j k → False) (s : State W) :
    R.act (L.act s) = L.act (R.act s) := by
  funext j
  by_cases hr : R.Target j
  · obtain ⟨i,g⟩ := hr
    have hi : ¬L.Target i := fun ⟨_,u⟩ => lr u g
    rw [hit g, keep hi]
    by_cases hl : L.Target j
    · obtain ⟨k,t⟩ := hl
      have hk : ¬R.Target k := fun ⟨_,u⟩ => rl u t
      rw [hit t, hit t, hit g, keep hk]
      cases s i <;> cases s k <;> cases s j <;> rfl
    rw [keep hl, keep hl, hit g]
  rw [keep hr]
  by_cases hl : L.Target j
  · obtain ⟨k,t⟩ := hl
    have hk : ¬R.Target k := fun ⟨_,u⟩ => rl u t
    rw [hit t, hit t, keep hr, keep hk]
  rw [keep hl, keep hl, keep hr]

end Layer

open Layer

/-- All B edges go into the new layer. Send an A edge to U if its source
is a B source, to V if only its target is shared, and to the new layer
otherwise. In the first two cases both endpoints are free in that slot. -/
theorem schedule (h : Shape D L U V R) (k : Shape D R V U L) :
    ∃ X Y Z : Layer W, Only D X ∧ Only D Y ∧ Only D Z ∧ ∀ s,
      (V.restrict D).act ((extra k).act ((extra h).act ((U.restrict D).act s))) =
        Z.act (Y.act (X.act s)) := by
  let A := extra h
  let B := extra k
  let P := fun i (_ : W) => B.Source i
  let Q := fun (_ : W) j => ¬ B.Target j
  let first := A.filter P
  let rest := A.filter fun i j => ¬P i j
  let mid := rest.filter Q
  let last := rest.filter fun i j => ¬Q i j
  have left : (U.restrict D).Apart first := by
    rintro i j ⟨g, s⟩
    obtain ⟨_,t⟩ := s
    exact ⟨(extra_free t).1, (extra_free g).2⟩
  have right : (V.restrict D).Apart last := by
    rintro i j ⟨⟨g,_⟩, t⟩
    have hj : B.Target j := Classical.byContradiction t
    obtain ⟨_,f⟩ := hj
    exact ⟨(extra_free g).1, (extra_free f).2⟩
  have center : B.Apart mid := by
    rintro i j ⟨⟨g,src⟩,dst⟩
    exact ⟨⟨src, fun ⟨_,t⟩ => no_cross t g⟩, ⟨fun ⟨_,t⟩ => no_cross g t, dst⟩⟩
  have ho : Only D A := extra_only h
  have hr : Only D rest := ho.filter _
  refine ⟨_,_,_, (restrict_only D U).join (h := left) (ho.filter _),
    (extra_only k).join (h := center) (hr.filter _),
    (hr.filter _).join (h := right.symm) (restrict_only D V), ?_⟩
  intro s
  have exchange : ∀ x, B.act (rest.act x) = rest.act (B.act x) :=
    commute (fun _ _ _ u v => no_cross u.1 v) (fun _ _ _ u v => no_cross u v.1)
  rw [join_act, join_act, join_act]
  rw [split_act (extra h) P, exchange, split_act rest Q]

end Q1Grover.Borrowed
