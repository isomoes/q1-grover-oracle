import Q1Grover.BorrowedTwoDifferent
import Q1Grover.BorrowedTwoClosedBase

/-! Equality in the ordinary-wire overlap bound for one relay. -/
namespace Q1Grover.Borrowed.Tradeoff.TightCase
open Width Layer GateBound Width.Six Classical Two Two.ClosedPart Small

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}
  {x y p q a b : W} {C : Finset W}

/-- All repeated positions are internal, and no edge crosses the boundary. -/
structure Frame (C : Finset W) (L U V R A B : Layer W) : Prop where
  l : ClosedOn (· ∈ C) L
  u : ClosedOn (· ∈ C) U
  v : ClosedOn (· ∈ C) V
  r : ClosedOn (· ∈ C) R
  left : Only (· ∈ C) A
  right : Only (· ∈ C) B
  uv : busy U ∩ busy V ⊆ C
  front : busy L ∩ (busy U ∪ busy V) ⊆ C
  back : busy R ∩ (busy U ∪ busy V) ⊆ C
  lr : busy L ∩ busy R ⊆ C

theorem Frame.rev (h : Frame C L U V R A B) : Frame C R V U L B A := by
  exact ⟨h.r,h.v,h.u,h.l,h.right,h.left,by rw [Finset.inter_comm]; exact h.uv,
    by rw [Finset.union_comm]; exact h.back,by rw [Finset.union_comm]; exact h.front,
    by rw [Finset.inter_comm]; exact h.lr⟩

private theorem flank (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (e : A.gate x y) (g : U.gate x p) (v : V.gate q y) :
    4 ≤ (busy L ∩ (busy U ∪ busy V)).card ∧
    ((busy L ∩ (busy U ∪ busy V)).card ≤ 4 →
      ∀ ⦃i j⦄, i ∈ busy L ∩ (busy U ∪ busy V) → Link L i j → j ∈ busy U ∪ busy V) := by
  obtain ⟨c,hc⟩ := linked (Tight.leftA o.tight f e)
  obtain ⟨d,hd⟩ := linked (Tight.partnerA o.tight f e g)
  have yp : y ≠ p := fun t => (f.front.left e).2.2 ⟨_,t.symm ▸ g⟩
  have yd : y ≠ d := by rintro rfl; exact fork_pair o f e g hd.symm
  have pc : p ≠ c := by rintro rfl; exact fork_pair o f e g hc
  have cd : c ≠ d := fun t => yp (hc.symm.unique (t.symm ▸ hd.symm : Link L c p))
  have size : ({y,p,c,d} : Finset W).card = 4 := by simp [yp,hc.ne,yd,pc,hd.ne,cd]
  have mate {z} (h : Link L y z ∨ Link L p z) : z ∈ busy U ∪ busy V := by
    by_contra miss
    simp only [Finset.mem_union,mem_busy,not_or,not_not] at miss
    exact fork_mate o f e g h miss.1 miss.2
  have sub : ({y,p,c,d} : Finset W) ⊆ busy L ∩ (busy U ∪ busy V) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [Finset.mem_inter,mem_busy]
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨hc.active,Finset.mem_union_right _ (mem_busy.mpr fun t => t.2 ⟨_,v⟩)⟩
    · exact ⟨hd.active,Finset.mem_union_left _ (mem_busy.mpr fun t => t.2 ⟨_,g⟩)⟩
    · exact ⟨hc.symm.active,mate (.inl hc)⟩
    · exact ⟨hd.symm.active,mate (.inr hd)⟩
  refine ⟨size ▸ Finset.card_le_card sub,?_⟩
  intro le i j hi h
  rw [← Finset.eq_of_subset_of_card_le sub (by omega)] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact mate (.inl h)
  · exact mate (.inr h)
  · rw [h.unique hc.symm]
    exact Finset.mem_union_right _ (mem_busy.mpr fun t => t.2 ⟨_,v⟩)
  rw [h.unique hd.symm]
  exact Finset.mem_union_left _ (mem_busy.mpr fun t => t.2 ⟨_,g⟩)

private theorem side (close : ∀ ⦃i j⦄, i ∈ busy L ∩ (busy U ∪ busy V) →
      Link L i j → j ∈ busy U ∪ busy V)
    (le : (busy L ∩ (busy U ∪ busy V)).card ≤ 4)
    (sub : C ⊆ busy U ∪ busy V)
    (hy : ¬L.Idle y) (hp : ¬L.Idle p) (hb : ¬L.Idle b)
    (ht : L.Idle q → L.Idle a → False)
    (cq : ({y,p,b,q} : Finset W) ⊆ C) (ca : ({y,p,b,a} : Finset W) ⊆ C)
    (sq : ({y,p,b,q} : Finset W).card = 4) (sa : ({y,p,b,a} : Finset W).card = 4) :
    busy L ∩ (busy U ∪ busy V) ⊆ C ∧ ClosedOn (· ∈ C) L := by
  have aux {t} (ct : ({y,p,b,t} : Finset W) ⊆ C)
      (st : ({y,p,b,t} : Finset W).card = 4) (lt : ¬L.Idle t) :
      busy L ∩ (busy U ∪ busy V) ⊆ C := by
    have s : ({y,p,b,t} : Finset W) ⊆ busy L ∩ (busy U ∪ busy V) := by
      intro i hi
      refine Finset.mem_inter.mpr ⟨mem_busy.mpr ?_,sub (ct hi)⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> assumption
    rwa [← Finset.eq_of_subset_of_card_le s (by omega)]
  have inside : busy L ∩ (busy U ∪ busy V) ⊆ C := by
    by_cases h : L.Idle q
    · exact aux ca sa (ht h)
    exact aux cq sq h
  exact ⟨inside,fun _ _ hi g => inside (Finset.mem_inter.mpr ⟨mem_busy.mpr g.symm.active,
    close (Finset.mem_inter.mpr ⟨mem_busy.mpr g.active,sub hi⟩) g⟩)⟩

private theorem limits (cover : Finset.univ.filter D ⊆ busy R ∪ (busy L ∪ (busy U ∪ busy V)))
    (cap : 2*(L.cost+U.cost+V.cost+R.cost) ≤ dataCount D + 10)
    (mid : ({p,q} : Finset W) ⊆ busy U ∩ busy V) (pq : p ≠ q)
    (l : 4 ≤ (busy L ∩ (busy U ∪ busy V)).card)
    (r : 4 ≤ (busy R ∩ (busy U ∪ busy V)).card) :
    busy U ∩ busy V = {p,q} ∧ (busy L ∩ (busy U ∪ busy V)).card ≤ 4 ∧
    (busy R ∩ (busy U ∪ busy V)).card ≤ 4 ∧
    busy R ∩ (busy L ∪ (busy U ∪ busy V)) = busy R ∩ (busy U ∪ busy V) := by
  have hi : ¬Overlap L U V R 11 := by
    rw [overlap_iff]
    have := Finset.card_le_card cover
    unfold dataCount at cap
    omega
  unfold Overlap at hi
  have sub : busy R ∩ (busy U ∪ busy V) ⊆ busy R ∩ (busy L ∪ (busy U ∪ busy V)) :=
    fun _ i => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp i).1,
      Finset.mem_union_right _ (Finset.mem_inter.mp i).2⟩
  have := Finset.card_le_card sub
  have m := Finset.card_le_card mid
  have size : ({p,q} : Finset W).card = 2 := by simp [pq]
  exact ⟨(Finset.eq_of_subset_of_card_le mid (by omega)).symm,by omega,by omega,
    (Finset.eq_of_subset_of_card_le sub (by omega)).symm⟩

private theorem flank_dual (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (e : A.gate x y) (g : U.gate x p) (v : V.gate q y) :
    4 ≤ (busy R ∩ (busy U ∪ busy V)).card ∧
    ((busy R ∩ (busy U ∪ busy V)).card ≤ 4 →
      ∀ ⦃i j⦄, i ∈ busy R ∩ (busy U ∪ busy V) → Link R i j → j ∈ busy U ∪ busy V) := by
  have t := flank (Optimal.dual o.rev f.rev) (flipForm f.rev)
    (show A.dual.gate y x from e) (show V.dual.gate y q from v) (show U.dual.gate p x from g)
  simpa only [busyDual,dualLink,Finset.union_comm] using t

private theorem zeroIdle (z : B.cost = 0) (i : W) : B.Idle i := by
  by_contra h
  have t := Finset.card_pos.mpr ⟨i,mem_busy.mpr h⟩
  rw [busy_card,z] at t
  omega

private theorem forward (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (one : A.cost + B.cost = 1) (pos : 0 < A.cost)
    (cover : Finset.univ.filter D ⊆ busy R ∪ (busy L ∪ (busy U ∪ busy V)))
    (cap : 2*(L.cost+U.cost+V.cost+R.cost) ≤ dataCount D + 10) :
    ∃ C : Finset W, C.card = 6 ∧ (∀ i ∈ C, D i) ∧ Frame C L U V R A B := by
  obtain ⟨⟨x,y⟩,he⟩ := Finset.card_pos.mp pos
  have e : A.gate x y := mem_edges.mp he
  have s := single_of_cost (by omega : A.cost ≤ 1) e
  have z := zeroIdle (by omega : B.cost = 0)
  obtain ⟨p,g⟩ := Minimal.occupiedA (Tight.minimal o.tight) f e
  obtain ⟨q,v⟩ := Minimal.occupiedB (Tight.minimal (Optimal.tight o.rev)) f.rev e
  have pq : p ≠ q := fun eq => fork_shared o f e g (eq.symm ▸ v)
  have uy := (f.front.left e).2
  have vx := (f.back.right e).1
  have xp : Link U x p := .inl g
  have qy : Link V q y := .inl v
  have vp := Tight.partnerAV o.tight f e g
  have uq := Tight.partnerBV (Optimal.tight o.rev) f.rev e v
  obtain ⟨a,qa⟩ := linked uq
  obtain ⟨b,pb⟩ := linked vp
  have mid : ({p,q} : Finset W) ⊆ busy U ∩ busy V := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_inter,mem_busy]
    exact ⟨⟨xp.symm.active,vp⟩,uq,qy.active⟩
  have l := flank o f e g v
  have r := flank_dual o f e g v
  obtain ⟨uv,lc,rc,lr⟩ := limits cover cap mid pq l.1 r.1
  have xy := Layer.ne e
  have xq : x ≠ q := by rintro rfl; exact qy.active vx
  have yp : y ≠ p := by rintro rfl; exact xp.symm.active uy
  have xa : x ≠ a := by rintro rfl; exact pq (xp.unique qa.symm)
  have ya : y ≠ a := by rintro rfl; exact qa.symm.active uy
  have pa : p ≠ a := by rintro rfl; exact xq (xp.symm.unique qa.symm)
  have xb : x ≠ b := by rintro rfl; exact pb.symm.active vx
  have yb : y ≠ b := by rintro rfl; exact pq (pb.symm.unique qy.symm)
  have qb : q ≠ b := by rintro rfl; exact yp (qy.unique pb.symm)
  have va : V.Idle a := by
    by_contra t
    have ha : a ∈ busy U ∩ busy V := Finset.mem_inter.mpr
      ⟨mem_busy.mpr qa.symm.active,mem_busy.mpr t⟩
    simp [uv,pa.symm,qa.ne.symm] at ha
  have ub : U.Idle b := by
    by_contra t
    have hb : b ∈ busy U ∩ busy V := Finset.mem_inter.mpr
      ⟨mem_busy.mpr t,mem_busy.mpr pb.symm.active⟩
    simp [uv,pb.ne.symm,qb.symm] at hb
  have ab : a ≠ b := by rintro rfl; exact pb.symm.active va
  let C : Finset W := {x,y,p,q,a,b}
  have six : C.card = 6 := by
    simp [C,xy,xp.ne,xq,xa,xb,yp,qy.ne.symm,ya,yb,pq,pa,pb.ne,qa.ne,qb,ab]
  have sub : C ⊆ busy U ∪ busy V := by
    simp only [C,Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_union,mem_busy]
    exact ⟨.inl xp.active,.inr qy.symm.active,.inl xp.symm.active,.inr qy.active,
      .inl qa.symm.active,.inr pb.symm.active⟩
  have data : ∀ i ∈ C, D i := by
    intro i hi
    have aux {M : Layer W} (m : Only D M) (w : i ∈ busy M) : D i := by
      obtain ⟨j,h|h⟩ := linked (mem_busy.mp w)
      · exact (m h).1
      exact (m h).2
    exact (Finset.mem_union.mp (sub hi)).elim (aux f.u) (aux f.v)
  have aq := s.idle xq.symm qy.ne
  have aa := s.idle xa.symm ya.symm
  have ap := idleDual.mpr (s.idle xp.ne.symm yp.symm)
  have ai := idleDual.mpr (s.idle xb.symm yb.symm)
  have od : Optimal D R.dual V.dual U.dual L.dual A.dual B.dual := Optimal.dual o.rev f.rev
  have fd := flipForm f.rev
  have ed : A.dual.gate y x := e
  have gd : U.dual.gate p x := g
  have bd := dualLink.mpr pb
  have zp := idleDual.mpr (z p)
  have zb := idleDual.mpr (z b)
  have lb : ¬L.Idle b := fun h =>
    exchange_back od fd ed gd bd ap zp ai zb (idleDual.mpr ub) (idleDual.mpr h)
  have ra : ¬R.Idle a := exchange_back o f e v qa aq (z q) aa (z a) va
  obtain ⟨front,cl⟩ := side (l.2 lc) lc sub (Tight.leftA o.tight f e)
    (Tight.partnerA o.tight f e g) lb (exchange_free o f e v qa aq (z q) aa (z a))
    (by simp [C,Finset.insert_subset_iff]) (by simp [C,Finset.insert_subset_iff])
    (by simp [yp,yb,qy.ne.symm,pb.ne,pq,qb.symm])
    (by simp [yp,yb,ya,pb.ne,pa,ab.symm])
  have free : R.Idle p → R.Idle b → False := fun i j =>
    exchange_free od fd ed gd bd ap zp ai zb (idleDual.mpr i) (idleDual.mpr j)
  obtain ⟨back,cr⟩ := side (r.2 rc) rc sub (Tight.leftB (Optimal.tight o.rev) f.rev e)
    (Tight.partnerB (Optimal.tight o.rev) f.rev e v) ra free
    (by simp [C,Finset.insert_subset_iff]) (by simp [C,Finset.insert_subset_iff])
    (by simp [xq,xa,xp.ne,qa.ne,pq.symm,pa.symm])
    (by simp [xq,xa,xb,qa.ne,qb,ab])
  refine ⟨C,six,data,cl,?_,?_,cr,?_,?_,?_,front,back,?_⟩
  · intro i j hi h
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [C,h.unique xp]
    · exact (h.active uy).elim
    · simp [C,h.unique xp.symm]
    · simp [C,h.unique qa]
    · simp [C,h.unique qa.symm]
    exact (h.active ub).elim
  · intro i j hi h
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.active vx).elim
    · simp [C,h.unique qy.symm]
    · simp [C,h.unique pb]
    · simp [C,h.unique qy]
    · exact (h.active va).elim
    simp [C,h.unique pb.symm]
  · intro i j h
    simp [C,(s.uniq h).1,(s.uniq h).2]
  · exact fun i j h => ((z i).1 ⟨j,h⟩).elim
  · simp [uv,C,Finset.insert_subset_iff]
  intro i hi
  apply back
  rw [← lr]
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).2,
    Finset.mem_union_left _ (Finset.mem_inter.mp hi).1⟩

theorem frame (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (one : A.cost + B.cost = 1)
    (cover : Finset.univ.filter D ⊆ busy R ∪ (busy L ∪ (busy U ∪ busy V)))
    (cap : 2*(L.cost+U.cost+V.cost+R.cost) ≤ dataCount D + 10) :
    ∃ C : Finset W, C.card = 6 ∧ (∀ i ∈ C, D i) ∧ Frame C L U V R A B := by
  by_cases pos : 0 < A.cost
  · exact forward o f one pos cover cap
  have eq : busy L ∪ (busy R ∪ (busy V ∪ busy U)) = busy R ∪ (busy L ∪ (busy U ∪ busy V)) :=
    by ac_rfl
  obtain ⟨C,s,d,h⟩ := forward o.rev f.rev (by omega) (by omega)
    (by rw [eq]; exact cover) (by omega)
  exact ⟨C,s,d,h.rev⟩

end Q1Grover.Borrowed.Tradeoff.TightCase
