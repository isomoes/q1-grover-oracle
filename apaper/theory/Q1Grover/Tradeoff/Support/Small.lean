import Q1Grover.Tradeoff.Tight.Local

namespace Q1Grover.Borrowed.Tradeoff.Tight
open Width Layer Width.Six Two Classical Finset

variable {W : Type} [Fintype W] {L U V R M : Layer W} {x y p q a b : W}
  {S T C : Finset W}

private theorem coverCost (sub : S ⊆ busy M)
    (hit : ∀ ⦃i j⦄, Link M i j → i ∈ S ∨ j ∈ S) : M.cost ≤ S.card := by
  have h : busy M ⊆ S ∪ neighbours M S := by
    intro i hi
    obtain ⟨j,g⟩ := linked (mem_busy.mp hi)
    exact mem_union.mpr ((hit g).imp_right fun hj => mem_neighbours.mpr ⟨j,hj,g.symm⟩)
  have bound := (card_le_card h).trans (card_union_le _ _)
  rw [busy_card, neighbours_card sub] at bound
  omega

/-- Charge U to L. Charge V to U or to the remaining L positions.
The two V edges at q and p can always be charged away from y and b. -/
private theorem middle (f : Frame L U V R x y p q a b) :
    U.cost + V.cost + 2 ≤ (busy L ∩ (busy U ∪ busy V)).card + (busy U ∩ busy V).card := by
  obtain ⟨_,hp,_⟩ := f.left p (.inr rfl)
  obtain ⟨_,hy,_⟩ := f.left y (.inl rfl)
  let A := busy L ∩ busy U
  let B := busy L ∩ (busy U ∪ busy V)
  let D := (busy U ∩ busy V) ∪ (B \ A)
  have uc : U.cost ≤ A.card := by
    apply coverCost (show A ⊆ busy U from inter_subset_right)
    intro i j g
    suffices ¬L.Idle i ∨ ¬L.Idle j from this.imp
      (fun h => mem_inter.mpr ⟨mem_busy.mpr h,mem_busy.mpr g.active⟩)
      (fun h => mem_inter.mpr ⟨mem_busy.mpr h,mem_busy.mpr g.symm.active⟩)
    by_cases hi : i = x
    · subst i
      rw [g.unique f.xp]
      exact .inr hp.active
    by_cases hj : j = x
    · subst j
      rw [g.symm.unique f.xp]
      exact .inl hp.active
    exact not_and_or.mp (f.umove i j g hi hj).1
  have ds : D ⊆ busy V := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (mem_inter.mp h).2
    obtain ⟨hb,ha⟩ := mem_sdiff.mp h
    obtain ⟨hl,huv⟩ := mem_inter.mp hb
    exact (mem_union.mp huv).resolve_left fun hu => ha (mem_inter.mpr ⟨hl,hu⟩)
  have put {i} (v : ¬V.Idle i) (h : ¬(U.Idle i ∧ L.Idle i)) : i ∈ D := by
    by_cases u : U.Idle i
    · exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨mem_busy.mpr fun l => h ⟨u,l⟩,mem_union_right _ (mem_busy.mpr v)⟩,
         fun t => mem_busy.mp (mem_inter.mp t).2 u⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨mem_busy.mpr u,mem_busy.mpr v⟩)
  let E : Finset W := {y,b}
  have yb : y ≠ b := by
    rintro rfl
    exact f.pq (f.pb.symm.unique f.qy.symm)
  have es : E ⊆ D := by
    intro i hi
    simp only [E,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact put f.qy.symm.active fun h => hy.active h.2
    exact put f.pb.symm.active f.ub
  have special {i j} (g : Link V i j) (hi : i ∈ E) : j ∈ D \ E := by
    simp only [E,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [g.unique f.qy.symm]
      have qb : q ≠ b := by
        rintro rfl
        exact f.yp (f.qy.unique f.pb.symm)
      exact mem_sdiff.mpr ⟨put f.qy.active (fun h => f.qa.active h.1),
        by simp [E,f.qy.ne,qb]⟩
    rw [g.unique f.pb.symm]
    exact mem_sdiff.mpr ⟨put f.pb.active (fun h => f.xp.symm.active h.1),
      by simp [E,f.yp.symm,f.pb.ne]⟩
  have vc : V.cost ≤ (D \ E).card := by
    apply coverCost (Subset.trans sdiff_subset ds)
    intro i j g
    by_cases hi : i ∈ E
    · exact .inr (special g hi)
    by_cases hj : j ∈ E
    · exact .inl (special g.symm hj)
    have h := (f.vmove i j g (by rintro rfl; exact hi (by simp [E]))
      (by rintro rfl; exact hj (by simp [E]))).2
    by_cases t : U.Idle i ∧ L.Idle i
    · exact .inr (mem_sdiff.mpr ⟨put g.symm.active fun s => h ⟨t.1,s.1,t.2,s.2⟩,hj⟩)
    exact .inl (mem_sdiff.mpr ⟨put g.active t,hi⟩)
  have ab : A ⊆ B := fun _ h => mem_inter.mpr
    ⟨(mem_inter.mp h).1,mem_union_left _ (mem_inter.mp h).2⟩
  have ed := card_sdiff_add_card_eq_card es
  have ba := card_sdiff_add_card_eq_card ab
  have ec : E.card = 2 := by simp [E,yb]
  have dc : D.card ≤ _ := card_union_le (busy U ∩ busy V) (B \ A)
  change U.cost + V.cost + 2 ≤ B.card + _
  omega

private theorem four (g : Link M x p) (h : Link M y q) (xy : x ≠ y)
    (xq : x ≠ q) (yp : y ≠ p) :
    4 ≤ (busy M).card := by
  have pq : p ≠ q := by
    rintro rfl
    exact xy (g.symm.unique h.symm)
  have sz : ({x,p,y,q} : Finset W).card = 4 := by
    simp [g.ne,xy,xq,yp.symm,pq,h.ne]
  rw [← sz]
  apply card_le_card
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rw [mem_busy]
  rcases hi with rfl|rfl|rfl|rfl
  · exact g.active
  · exact g.symm.active
  · exact h.active
  exact h.symm.active

private theorem innerFour (f : Frame L U V R x y p q a b) : 4 ≤ (busy U).card := by
  apply four f.xp f.qa f.xq _ f.pq.symm
  rintro rfl
  exact f.pq (f.xp.unique f.qa.symm)

private theorem outerFour (f : Frame L U V R x y p q a b) :
    4 ≤ (neighbours L (busy L ∩ (busy U ∪ busy V)) ∩ (busy U ∪ busy V)).card := by
  let T := busy U ∪ busy V
  let N := L.restrict (· ∈ T)
  have inside {i} (hi : i = y ∨ i = p) : i ∈ T := by
    rcases hi with rfl|rfl
    · exact mem_union_right _ (mem_busy.mpr f.qy.symm.active)
    exact mem_union_left _ (mem_busy.mpr f.xp.symm.active)
  have pair {i} (hi : i = y ∨ i = p) : ∃ j, Link N i j ∧ j ≠ y ∧ j ≠ p := by
    obtain ⟨j,g,h,t⟩ := f.left i hi
    have hj : j ∈ T := mem_union.mpr (h.imp mem_busy.mpr mem_busy.mpr)
    exact ⟨j,g.imp (fun a => ⟨a,inside hi,hj⟩) (fun a => ⟨a,hj,inside hi⟩),t⟩
  obtain ⟨c,g,_,cp⟩ := pair (.inl rfl : y = y ∨ y = p)
  obtain ⟨d,h,dy,_⟩ := pair (.inr rfl : p = y ∨ p = p)
  apply (four g h f.yp dy.symm cp.symm).trans
  apply card_le_card
  intro i hi
  obtain ⟨j,t⟩ := linked (mem_busy.mp hi)
  have aux : Link L j i ∧ j ∈ T ∧ i ∈ T := by
    rcases t with t|t
    · exact ⟨.inr t.1,t.2.2,t.2.1⟩
    exact ⟨.inl t.1,t.2⟩
  exact mem_inter.mpr ⟨mem_neighbours.mpr ⟨j,
    mem_inter.mpr ⟨mem_busy.mpr aux.1.active,aux.2.1⟩,aux.1⟩,aux.2.2⟩

private theorem ncard (M : Layer W) (T : Finset W) :
    (neighbours M (busy M ∩ T)).card = (busy M ∩ T).card :=
  neighbours_card inter_subset_left

private theorem outerBound (f : Frame L U V R x y p q a b) :
    4 ≤ (busy L ∩ (busy U ∪ busy V)).card := by
  rw [← ncard]
  exact (outerFour f).trans (card_le_card inter_subset_left)

private theorem nsub (M : Layer W) (T : Finset W) :
    neighbours M (busy M ∩ T) ⊆ busy M := by
  intro i hi
  obtain ⟨j,_,g⟩ := mem_neighbours.mp hi
  exact mem_busy.mpr g.symm.active

private theorem expand (M : Layer W) (T : Finset W) {i j : W} (g : Link M i j)
    (hi : i ∈ T ∪ neighbours M (busy M ∩ T)) :
    j ∈ T ∪ neighbours M (busy M ∩ T) := by
  rcases mem_union.mp hi with h|h
  · exact mem_union_right _ (mem_neighbours.mpr
      ⟨i,mem_inter.mpr ⟨mem_busy.mpr g.active,h⟩,g⟩)
  obtain ⟨k,hk,t⟩ := mem_neighbours.mp h
  rw [g.unique t.symm]
  exact mem_union_left _ (mem_inter.mp hk).2

private def Stable (M : Layer W) (C : Finset W) :=
  ∀ ⦃i j⦄, Link M i j → i ∈ C → j ∈ C

/-- Expand along the side with larger overlap. The opposite side has
exactly four internal positions and cannot touch a newly added point. -/
private theorem extendSide (f : Frame L U V R x y p q a b)
    (low : ¬Overlap L U V R 12)
    (order : (busy R ∩ (busy U ∪ busy V)).card ≤ (busy L ∩ (busy U ∪ busy V)).card) :
    ∃ C : Finset W, C.card ≤ 7 ∧ busy U ∪ busy V ⊆ C ∧
      C ⊆ busy R ∪ (busy L ∪ (busy U ∪ busy V)) ∧ Stable L C ∧ Stable R C := by
  let T := busy U ∪ busy V
  let N := neighbours L (busy L ∩ T)
  let P := neighbours R (busy R ∩ T)
  have mid : 2 ≤ (busy U ∩ busy V).card := by
    have sz : ({p,q} : Finset W).card = 2 := by simp [f.pq]
    rw [← sz]
    apply card_le_card
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact mem_inter.mpr ⟨mem_busy.mpr f.xp.symm.active,mem_busy.mpr f.pb.active⟩
    exact mem_inter.mpr ⟨mem_busy.mpr f.qa.active,mem_busy.mpr f.qy.active⟩
  have rs : busy R ∩ T ⊆ busy R ∩ (busy L ∪ T) := fun _ hi =>
    mem_inter.mpr ⟨(mem_inter.mp hi).1,mem_union_right _ (mem_inter.mp hi).2⟩
  have rle := card_le_card rs
  have r := outerFour f.rev
  have mc := middle f.rev
  rw [union_comm (busy V) (busy U)] at r mc
  rw [inter_comm (busy V) (busy U)] at mc
  have l := outerFour f
  have nl : N.card = (busy L ∩ T).card := ncard _ _
  have pr : P.card = (busy R ∩ T).card := ncard _ _
  have rsub : P ∩ T ⊆ P := inter_subset_left
  have rl := card_le_card rsub
  unfold Overlap at low
  change ¬12 ≤ (busy U ∩ busy V).card + (busy L ∩ T).card + (busy R ∩ (busy L ∪ T)).card at low
  change (busy R ∩ T).card ≤ (busy L ∩ T).card at order
  change 4 ≤ (P ∩ T).card at r
  change 4 ≤ (N ∩ T).card at l
  change V.cost + U.cost + 2 ≤ (busy R ∩ T).card + (busy U ∩ busy V).card at mc
  have pe : P ∩ T = P := eq_of_subset_of_card_le rsub (by omega)
  have ps : P ⊆ T := pe ▸ (show P ∩ T ⊆ T from inter_subset_right)
  refine ⟨T ∪ N, ?_, subset_union_left, ?_, fun _ _ g => expand L T g, ?_⟩
  · have ht := card_union_add_card_inter (busy U) (busy V)
    rw [busy_card,busy_card] at ht
    change T.card + (busy U ∩ busy V).card = _ at ht
    have hn := card_union_add_card_inter N T
    rw [union_comm T N]
    omega
  · intro i hi
    apply mem_union_right
    rcases mem_union.mp hi with h|h
    · exact mem_union_right _ h
    exact mem_union_left _ (nsub L T h)
  intro i j g hi
  have it : i ∈ T := by
    rcases mem_union.mp hi with h|h
    · exact h
    by_cases small : N.card ≤ 4
    · have eq : N ∩ T = N := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact (mem_inter.mp (show i ∈ N ∩ T by rw [eq]; exact h)).2
    have eq := eq_of_subset_of_card_le rs (by omega)
    have z : i ∈ busy R ∩ (busy L ∪ T) :=
      mem_inter.mpr ⟨mem_busy.mpr g.active,mem_union_left _ (nsub L T h)⟩
    rw [← eq] at z
    exact (mem_inter.mp z).2
  exact mem_union_left _ (ps (mem_neighbours.mpr ⟨i,mem_inter.mpr ⟨mem_busy.mpr g.active,it⟩,g⟩))

private theorem extendBoth (f : Frame L U V R x y p q a b) (low : ¬Overlap L U V R 12) :
    ∃ C : Finset W, C.card ≤ 7 ∧ busy U ∪ busy V ⊆ C ∧
      C ⊆ busy R ∪ (busy L ∪ (busy U ∪ busy V)) ∧ Stable L C ∧ Stable R C := by
  rcases le_total (busy R ∩ (busy U ∪ busy V)).card (busy L ∩ (busy U ∪ busy V)).card
    with h|h
  · exact extendSide f low h
  rw [union_comm (busy U) (busy V)] at h
  obtain ⟨C,sz,sub,top,r,l⟩ := extendSide f.rev (fun t => low t.rev) h
  rw [union_comm (busy V) (busy U)] at sub
  rw [show busy L ∪ (busy R ∪ (busy V ∪ busy U)) =
      busy R ∪ (busy L ∪ (busy U ∪ busy V)) by ac_rfl] at top
  exact ⟨C,sz,sub,top,l,r⟩

private theorem keepCost (s : Stable M C) (sub : S ⊆ busy M) (inc : S ⊆ C)
    (size : 4 ≤ S.card) : 2 ≤ (M.restrict (· ∈ C)).cost := by
  have kept : S ⊆ busy (M.restrict (· ∈ C)) := by
    intro i hi
    obtain ⟨j,g⟩ := linked (mem_busy.mp (sub hi))
    have hj := s g (inc hi)
    have t : Link (M.restrict (· ∈ C)) i j :=
      g.imp (fun a => ⟨a,inc hi,hj⟩) (fun a => ⟨a,hj,inc hi⟩)
    exact mem_busy.mpr t.active
  have h := size.trans (card_le_card kept)
  rw [busy_card] at h
  omega

omit [Fintype W] in
private theorem Stable.iff (s : Stable M C) {i j : W} (g : M.gate i j) :
    i ∈ C ↔ j ∈ C :=
  ⟨s (.inl g),s (.inr g)⟩

/-- A low-overlap frame has a closed support of size at most seven containing
both middle layers and at least two gates from each of the four layers. -/
theorem Frame.small (f : Frame L U V R x y p q a b)
    (low : 2*(L.cost+U.cost+V.cost+R.cost) ≤
      (busy R ∪ (busy L ∪ (busy U ∪ busy V))).card + 11) :
    ∃ C : Finset W, C.card ≤ 7 ∧ x ∈ C ∧ y ∈ C ∧
      C ⊆ busy R ∪ (busy L ∪ (busy U ∪ busy V)) ∧
      (∀ ⦃i j⦄, L.gate i j ∨ U.gate i j ∨ V.gate i j ∨ R.gate i j → (i ∈ C ↔ j ∈ C)) ∧
      8 ≤ (L.restrict (· ∈ C)).cost + (U.restrict (· ∈ C)).cost +
        (V.restrict (· ∈ C)).cost + (R.restrict (· ∈ C)).cost := by
  obtain ⟨C,sz,sub,top,l,r⟩ := extendBoth f (by rw [overlap_iff]; omega)
  have us : busy U ⊆ C := Subset.trans subset_union_left sub
  have vs : busy V ⊆ C := Subset.trans subset_union_right sub
  have u : Stable U C := fun _ _ g _ => us (mem_busy.mpr g.symm.active)
  have v : Stable V C := fun _ _ g _ => vs (mem_busy.mpr g.symm.active)
  refine ⟨C,sz,us (mem_busy.mpr f.xp.active),vs (mem_busy.mpr f.qy.symm.active),top,?_,?_⟩
  · rintro i j (g|g|g|g)
    · exact l.iff g
    · exact u.iff g
    · exact v.iff g
    exact r.iff g
  have rb := outerBound f.rev
  rw [union_comm (busy V) (busy U)] at rb
  have lc := keepCost l inter_subset_left (Subset.trans inter_subset_right sub) (outerBound f)
  have rc := keepCost r inter_subset_left (Subset.trans inter_subset_right sub) rb
  have uc := keepCost u (Subset.refl _) us (innerFour f)
  have vc := keepCost v (Subset.refl _) vs (innerFour f.rev)
  omega

end Q1Grover.Borrowed.Tradeoff.Tight
