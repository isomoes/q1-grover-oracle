import Q1Grover.BorrowedOptimal

/-! Moving a V partner into U, with up to two CNOT corrections. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Width.Six Classical

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W} {x y q a b : W}
  {M N F G H J K P Z : Layer W}

section
omit [Fintype W]

private inductive Edge (i j : W) : Layer W → Prop
  | fwd (n : i ≠ j) : Edge i j (single i j n)
  | rev (n : j ≠ i) : Edge i j (single j i n)

private def Opt (i j : W) (T : Layer W) := T = empty ∨ Edge i j T

private theorem Edge.apart (e : Edge x y F) (i : M.Idle x) (j : M.Idle y) :
    M.Apart F := by
  cases e with
  | fwd n => exact space n i j
  | rev n => exact space n j i

private theorem Opt.apart (e : Opt x y F) (i : M.Idle x) (j : M.Idle y) :
    M.Apart F := by
  rcases e with rfl|e
  · exact fun _ _ h => False.elim h
  exact e.apart i j

private theorem Opt.idle (e : Opt x y F) (i : a ≠ x) (j : a ≠ y) : F.Idle a := by
  rcases e with rfl|e
  · exact ⟨fun ⟨_,h⟩ => False.elim h,fun ⟨_,h⟩ => False.elim h⟩
  cases e with
  | fwd n => exact (One.atom n).idle i j
  | rev n => exact (One.atom n).idle j i

private theorem bit (n : x ≠ y) (s : State W) (i : W) :
    (single x y n).act s i = if i = y then s y ^^ s x else s i :=
  (One.atom n).act s i

/-- Move the outside gate through F. J touches a, K touches q. -/
private theorem factor (u : Edge q a F) (d : Edge q b G ∨ Edge a b G)
    (qb : q ≠ b) (ab : a ≠ b) :
    ∃ J K : Layer W, Opt a b J ∧ Opt q b K ∧
      ∀ s, F.act (G.act s) = K.act (J.act (F.act s)) := by
  have qa : q ≠ a := by
    cases u with
    | fwd n => exact n
    | rev n => exact n.symm
  cases u <;> rcases d with d|d <;> cases d
  case' fwd.inl.fwd => refine ⟨empty,_,Or.inl rfl,Or.inr (.fwd qb),?_⟩
  case' fwd.inl.rev => refine ⟨_,_,Or.inr (.rev ab.symm),Or.inr (.rev qb.symm),?_⟩
  case' fwd.inr.fwd => refine ⟨_,_,Or.inr (.fwd ab),Or.inr (.fwd qb),?_⟩
  case' fwd.inr.rev => refine ⟨_,empty,Or.inr (.rev ab.symm),Or.inl rfl,?_⟩
  case' rev.inl.fwd => refine ⟨_,_,Or.inr (.fwd ab),Or.inr (.fwd qb),?_⟩
  case' rev.inl.rev => refine ⟨empty,_,Or.inl rfl,Or.inr (.rev qb.symm),?_⟩
  case' rev.inr.fwd => refine ⟨_,empty,Or.inr (.fwd ab),Or.inl rfl,?_⟩
  case' rev.inr.rev => refine ⟨_,_,Or.inr (.rev ab.symm),Or.inr (.rev qb.symm),?_⟩
  all_goals
    intro s
    funext i
    have := qa.symm
    have := qb.symm
    have := ab.symm
    by_cases ia : i = a
    · subst i; simp [bit, *] <;> cases s a <;> cases s b <;> cases s q <;> rfl
    by_cases iq : i = q
    · subst i; simp [bit, *] <;> cases s a <;> cases s b <;> cases s q <;> rfl
    by_cases ib : i = b
    · subst i; simp [bit, *] <;> cases s a <;> cases s b <;> cases s q <;> rfl
    simp [bit, *]

/-- Moving K through q → y can only add b → y. -/
private theorem finish (k : Opt q b K) (qy : q ≠ y) (by' : b ≠ y) :
    ∃ Z : Layer W, (Z = empty ∨ Z = single b y by') ∧
      ∀ s, (single q y qy).act (K.act s) = Z.act (K.act ((single q y qy).act s)) := by
  rcases k with rfl|k
  · exact ⟨empty,.inl rfl,fun s => by simp⟩
  cases k with
  | fwd n =>
    exact ⟨empty,.inl rfl,fun s => by
      rw [empty_act]; exact (One.atom qy).slide
        (fun ⟨_,h⟩ => n h.2) (fun ⟨_,h⟩ => qy h.1.symm) s⟩
  | rev n =>
    refine ⟨_,.inr rfl,?_⟩
    intro s
    funext i
    by_cases h : i = y
    · subst i
      simp [bit,qy.symm,by',n]
    simp [bit,h,by',qy]

private theorem backOrder (f : Form D L U V R A B) (s : State W) :
    full L U V R A B s = R.act (B.act (A.act (V.act (U.act (L.act s))))) := by
  have c : Cross B V := fun _ _ _ g t => (f.back.left g).2.1 ⟨_,t⟩
  have d : Cross V B := fun _ _ _ g t => (f.back.left t).1 ⟨_,g⟩
  have e : Cross A V := fun _ _ _ g t => (f.back.right g).2 ⟨_,t⟩
  have h : Cross V A := fun _ _ _ g t => (f.back.right t).1.2 ⟨_,g⟩
  rw [full,run,commute c d,commute e h]

private theorem slotSub (s : Slot M A B) (t : Sub N M) : Slot N A B := by
  have idle {i} (h : M.Idle i) : N.Idle i :=
    ⟨fun ⟨_,g⟩ => h.1 ⟨_,t g⟩,fun ⟨_,g⟩ => h.2 ⟨_,t g⟩⟩
  exact ⟨fun _ _ g => ⟨fun ⟨_,h⟩ => (s.left g).1 ⟨_,t h⟩,idle (s.left g).2⟩,
    fun _ _ g => ⟨idle (s.right g).1,fun ⟨_,h⟩ => (s.right g).2 ⟨_,t h⟩⟩⟩

private theorem slotJoin (s : Slot M A B) (a : A.Apart N) (b : B.Apart N)
    (z : M.Apart N) : Slot (M.join N z) A B := by
  constructor
  · intro i j g
    refine ⟨?_,One.joinIdle (s.left g).2 (a.symm g).2⟩
    rintro ⟨_,t|t⟩
    · exact (s.left g).1 ⟨_,t⟩
    exact (a.symm g).1.2 ⟨_,t⟩
  · intro i j g
    refine ⟨One.joinIdle (s.right g).1 (b.symm g).1,?_⟩
    rintro ⟨_,t|t⟩
    · exact (s.right g).2 ⟨_,t⟩
    exact (b.symm g).2.1 ⟨_,t⟩

private def Safe (D : W → Prop) (A B : Layer W) (i : W) :=
  D i ∧ A.Idle i ∧ B.Idle i

end

private structure Patch (D : W → Prop) (A B M N : Layer W) : Prop where
  only : Only D N
  left : A.Apart N
  right : B.Apart N
  fits : M.Apart N
  cost : N.cost ≤ 1

private theorem blank : Patch D A B M empty := by
  refine ⟨fun _ _ g => False.elim g,fun _ _ g => False.elim g,
    fun _ _ g => False.elim g,fun _ _ g => False.elim g,?_⟩
  simp [← source_card,Source,empty]

private theorem put (e : Opt x y F) (i : Safe D A B x) (j : Safe D A B y)
    (h : M.Apart F) : Patch D A B M F := by
  rcases e with rfl|e
  · exact blank
  refine ⟨?_,e.apart i.2.1 j.2.1,e.apart i.2.2 j.2.2,h,?_⟩
  · cases e with
    | fwd n => exact oneOnly n ⟨i.1,j.1⟩
    | rev n => exact oneOnly n ⟨j.1,i.1⟩
  cases e <;> have c := addCost h <;> rw [cost_join] at c <;> omega

private structure SplitOff (M N F : Layer W) : Prop where
  sub : Sub N M
  cost : N.cost ≤ M.cost
  act : ∀ s, M.act s = F.act (N.act s)

private theorem detach (g : Link U q a) :
    ∃ N F : Layer W, SplitOff U N F ∧ Edge q a F ∧ N.Idle q ∧ N.Idle a ∧
      U.cost = N.cost + 1 := by
  rcases g with g|g
  · exact ⟨_,_,⟨subDel,(delCost g).symm ▸ Nat.le_succ _,peel g⟩,.fwd (ne g),
      (freed g).1,(freed g).2,delCost g⟩
  exact ⟨_,_,⟨subDel,(delCost g).symm ▸ Nat.le_succ _,peel g⟩,.rev (ne g),
    (freed g).2,(freed g).1,delCost g⟩

private theorem untouched : SplitOff M M empty :=
  ⟨subSelf,le_rfl,fun s => (empty_act (M.act s)).symm⟩

omit [Fintype W] in
private theorem subIdle (h : Sub N M) (i : M.Idle x) : N.Idle x :=
  ⟨fun ⟨_,g⟩ => i.1 ⟨_,h g⟩,fun ⟨_,g⟩ => i.2 ⟨_,h g⟩⟩

/- M and N are the untouched remainders of L and U. In chronological order,
   the local word G F H becomes P J H K Z, where H is q → y. The direct gate
   x → y goes in layer three and commutes with the last correction Z. -/
private theorem install (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (g : A.gate x y) (v : V.gate q y) (aq : A.Idle q) (bq : B.Idle q)
    (l : SplitOff L M G) (u : SplitOff U N F) (uc : U.cost = N.cost + 1)
    (nq : N.Idle q) (ng : N.Apart G)
    (p : Patch D (del A x) B M P) (np : N.Apart P)
    (j : Patch D (del A x) B N J) (jq : J.Idle q) (jy : J.Idle y)
    (k : Patch D (del A x) B (del V q) K) (kx : K.Idle x) (ky : K.Idle y)
    (z : Patch D (del A x) B R Z) (vz : (del V q).Apart Z)
    (zx : ¬Z.Target x) (zy : ¬Z.Source y)
    (word : ∀ s, (single q y (ne v)).act (F.act (G.act s)) =
      Z.act (K.act ((single q y (ne v)).act (J.act (P.act s))))) : False := by
  have base := f.shrink (subDel (i := x)) subSelf
  have ab := (Minimal.apart (Tight.minimal (Optimal.tight o)) f).symm g
  have h := space (ne v) (One.joinIdle (z := j.fits) nq jq)
    (One.joinIdle (subIdle u.sub (f.front.left g).2) jy)
  have e := space (ne g)
    (One.joinIdle (z := k.fits) (One.dropIdle q (f.back.right g).1) kx)
    (One.joinIdle (freed v).2 ky)
  have sl := slotJoin (slotSub base.front u.sub) j.left j.right j.fits
  have sr := slotJoin (slotSub base.back (subDel (i := q))) k.right k.left k.fits
  have lm : Only D M := fun _ _ t => f.l (l.sub t)
  have un : Only D N := fun _ _ t => f.u (u.sub t)
  have vv : Only D (del V q) := f.v.filter _
  have new : Form D (M.join P p.fits) ((N.join J j.fits).join _ h)
      (((del V q).join K k.fits).join _ e) (R.join Z z.fits) (del A x) B :=
    { base with
      l := lm.join p.only
      u := (un.join j.only).join (oneOnly _ (f.v v))
      v := (vv.join k.only).join (oneOnly _ (f.a g))
      r := f.r.join z.only
      front := sl.add h (One.dropIdle x aq).2 (freed g).2 bq ab.2.1
      back := sr.add e ab.1.2 ab.2 (freed g).1 (freed g).2.1
      outerA := fun _ _ t =>
        ⟨One.joinIdle (subIdle l.sub (base.outerA t).1) (p.left.symm t).1,
         One.joinIdle (base.outerA t).2 (z.left.symm t).2⟩
      outerB := fun _ _ t =>
        ⟨One.joinIdle (base.outerB t).1 (z.right.symm t).1,
         One.joinIdle (subIdle l.sub (base.outerB t).2) (p.right.symm t).2⟩ }
  have ac := delCost g
  have vc := delCost v
  have res := o new (by
    funext s
    have ve := space (ne g) (One.dropIdle q (f.back.right g).1) (freed v).2
    rw [backOrder f,backOrder new,peel' g,peel' v,u.act,l.act,← apartAct ng,apartAct ve,
      join_act z.fits,apartAct z.fits,apartAct z.right,apartAct z.left,
      join_act e,join_act k.fits,join_act h,join_act j.fits,join_act p.fits,
      ← apartAct np,apartAct k.fits,apartAct ve,apartAct vz,
      ← (One.atom (ne g)).slide zx zy,word]) (by
    rw [addCost,addCost,cost_join,cost_join,cost_join,cost_join]
    have := l.cost
    have := p.cost
    have := j.cost
    have := k.cost
    have := z.cost
    omega)
  omega

omit [Fintype W] in
private theorem dataLink (h : Only D M) (e : Link M x y) : D x ∧ D y :=
  e.elim (fun t => h t) (fun t => (h t).symm)

omit [Fintype W] in
private theorem emptyIdle : (empty : Layer W).Idle x :=
  ⟨fun ⟨_,h⟩ => False.elim h,fun ⟨_,h⟩ => False.elim h⟩

omit [Fintype W] in
private theorem emptyApart : M.Apart empty := fun _ _ h => False.elim h

variable (o : Optimal D L U V R A B) (f : Form D L U V R A B) (g : A.gate x y)
  (v : V.gate q y) (u : Link U q a) (aq : A.Idle q) (bq : B.Idle q)
  (aa : A.Idle a) (ba : B.Idle a)
include o f g v u aq bq aa ba

theorem exchange_free (lq : L.Idle q) (la : L.Idle a) : False := by
  obtain ⟨N,F,t,e,nq,na,c⟩ := detach u
  have sq : Safe D (del A x) B q := ⟨(f.v v).1,One.dropIdle x aq,bq⟩
  have sa : Safe D (del A x) B a := ⟨(dataLink f.u u).2,One.dropIdle x aa,ba⟩
  exact install o f g v aq bq untouched t c nq emptyApart
    (put (Or.inr e) sq sa (e.apart lq la)) (e.apart nq na)
    blank emptyIdle emptyIdle blank emptyIdle emptyIdle
    blank emptyApart emptyIdle.2 emptyIdle.1 (fun s => by simp)

theorem exchange_back (va : V.Idle a) (ra : R.Idle a) : False := by
  obtain ⟨N,F,t,e,nq,_,c⟩ := detach u
  have sq : Safe D (del A x) B q := ⟨(f.v v).1,One.dropIdle x aq,bq⟩
  have sa : Safe D (del A x) B a := ⟨(dataLink f.u u).2,One.dropIdle x aa,ba⟩
  have sy : Safe D (del A x) B y := ⟨(f.a g).2,(freed g).2,
    ((Minimal.apart (Tight.minimal (Optimal.tight o)) f).symm g).2⟩
  have xa : x ≠ a := by rintro rfl; exact aa.1 ⟨_,g⟩
  have xq : x ≠ q := by rintro rfl; exact aq.1 ⟨_,g⟩
  have ay : a ≠ y := by rintro rfl; exact aa.2 ⟨_,g⟩
  have k : Opt q a F := Or.inr e
  obtain ⟨Z,z,w⟩ := finish k (ne v) ay
  have ez : Opt a y Z := by
    rcases z with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr (.fwd ay)
  have vz := ez.apart (One.dropIdle q va) (freed v).2
  have rz := ez.apart ra (f.outerA g).2
  refine install o f g v aq bq untouched t c nq emptyApart blank emptyApart
    blank emptyIdle emptyIdle
    (put k sq sa (e.apart (freed v).1 (One.dropIdle q va)))
    (k.idle xq xa) (k.idle (ne v).symm ay.symm)
    (put ez sa sy rz) vz (ez.idle xa (ne g)).2 ?_ (fun s => by simpa using w s)
  rcases z with rfl|rfl
  · exact emptyIdle.1
  exact fun ⟨_,h⟩ => ay h.1.symm

theorem exchange_side (d : (Link L q b ∧ L.Idle a) ∨ (Link L a b ∧ L.Idle q))
    (ub : U.Idle b) (vb : V.Idle b) (rb : R.Idle b) : False := by
  have m : Minimal D L U V R A B := Tight.minimal (Optimal.tight o)
  have mr : Minimal D R V U L B A := Tight.minimal (Optimal.tight (Optimal.rev o))
  have ab : A.Idle b :=
    ⟨fun ⟨_,h⟩ => ub.1 (Minimal.occupiedA m f h),
     fun ⟨_,h⟩ => vb.2 (Minimal.occupiedB mr f.rev h)⟩
  have bb : B.Idle b :=
    ⟨fun ⟨_,h⟩ => vb.1 (Minimal.occupiedA mr f.rev h),
     fun ⟨_,h⟩ => ub.2 (Minimal.occupiedB m f h)⟩
  have db : D b := d.elim (fun h => (dataLink f.l h.1).2) (fun h => (dataLink f.l h.1).2)
  have sb : Safe D (del A x) B b := ⟨db,One.dropIdle x ab,bb⟩
  have sq : Safe D (del A x) B q := ⟨(f.v v).1,One.dropIdle x aq,bq⟩
  have sa : Safe D (del A x) B a := ⟨(dataLink f.u u).2,One.dropIdle x aa,ba⟩
  have sy : Safe D (del A x) B y := ⟨(f.a g).2,(freed g).2,((Minimal.apart m f).symm g).2⟩
  have xb : x ≠ b := by rintro rfl; exact ab.1 ⟨_,g⟩
  have xq : x ≠ q := by rintro rfl; exact aq.1 ⟨_,g⟩
  have ay : a ≠ y := by rintro rfl; exact aa.2 ⟨_,g⟩
  have by' : b ≠ y := by rintro rfl; exact ab.2 ⟨_,g⟩
  have qb : q ≠ b := by rintro rfl; exact u.active ub
  have nb : a ≠ b := by rintro rfl; exact u.symm.active ub
  obtain ⟨N,F,t,e,nq,na,c⟩ := detach u
  obtain ⟨M,G,l,dg,mq,ma⟩ : ∃ M G : Layer W, SplitOff L M G ∧
      (Edge q b G ∨ Edge a b G) ∧ M.Idle q ∧ M.Idle a := by
    rcases d with ⟨h,la⟩|⟨h,lq⟩
    · obtain ⟨M,G,l,dg,mq,_,_⟩ := detach h
      exact ⟨M,G,l,.inl dg,mq,subIdle l.sub la⟩
    obtain ⟨M,G,l,dg,ma,_,_⟩ := detach h
    exact ⟨M,G,l,.inr dg,subIdle l.sub lq,ma⟩
  have ib := subIdle t.sub ub
  have ng : N.Apart G := dg.elim (fun h => h.apart nq ib) (fun h => h.apart na ib)
  obtain ⟨J,K,j,k,w⟩ := factor e dg qb nb
  obtain ⟨Z,z,w'⟩ := finish k (ne v) by'
  have ez : Opt b y Z := by
    rcases z with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr (.fwd by')
  have vz := ez.apart (One.dropIdle q vb) (freed v).2
  have rz := ez.apart rb (f.outerA g).2
  refine install o f g v aq bq l t c nq ng
    (put (Or.inr e) sq sa (e.apart mq ma)) (e.apart nq na)
    (put j sa sb (j.apart na ib)) (j.idle u.ne qb) (j.idle ay.symm by'.symm)
    (put k sq sb (k.apart (freed v).1 (One.dropIdle q vb)))
    (k.idle xq xb) (k.idle (ne v).symm by'.symm)
    (put ez sb sy rz) vz (ez.idle xb (ne g)).2 ?_ (fun s => by rw [w,w'])
  rcases z with rfl|rfl
  · exact emptyIdle.1
  exact fun ⟨_,h⟩ => by' h.1.symm

end Q1Grover.Borrowed.Two
