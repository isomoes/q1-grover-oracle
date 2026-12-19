import Q1Grover.BorrowedTwoSets
import Q1Grover.BorrowedTwoExchange

/-! Unequal partner sets force extra overlap on both sides. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Width.Six Classical

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}
  {q a : W}

/-- The three local obstructions for the U edge incident to a V partner. -/
private structure Blocked (L U V R : Layer W) (q a : W) : Prop where
  front : L.Idle q → L.Idle a → False
  back : V.Idle a → R.Idle a → False
  side : ∀ b, ((Link L q b ∧ L.Idle a) ∨ (Link L a b ∧ L.Idle q)) →
    U.Idle b → V.Idle b → R.Idle b → False

private theorem blocked (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (hq : q ∈ partners V B A) (u : Link U q a)
    (aq : A.Idle q) (bq : B.Idle q) (aa : A.Idle a) (ba : B.Idle a) :
    Blocked L U V R q a := by
  rcases (partner_iff o.rev f.rev).mp hq with ⟨_,_,g,v⟩|⟨_,_,g,v⟩
  · have t := dualLink.mpr u
    have i := idleDual.mpr bq
    have j := idleDual.mpr aq
    have k := idleDual.mpr ba
    have m := idleDual.mpr aa
    refine ⟨fun l r => exchange_free (o.dual f) (flipForm f) g v t i j k m
      (idleDual.mpr l) (idleDual.mpr r),
      fun l r => exchange_back (o.dual f) (flipForm f) g v t i j k m
      (idleDual.mpr l) (idleDual.mpr r),?_⟩
    intro b d ub vb rb
    exact exchange_side (o.dual f) (flipForm f) g v t i j k m
      (d.imp (fun h => ⟨dualLink.mpr h.1,idleDual.mpr h.2⟩)
        (fun h => ⟨dualLink.mpr h.1,idleDual.mpr h.2⟩))
      (idleDual.mpr ub) (idleDual.mpr vb) (idleDual.mpr rb)
  exact ⟨exchange_free o f g v u aq bq aa ba,exchange_back o f g v u aq bq aa ba,
    fun _ => exchange_side o f g v u aq bq aa ba⟩

private structure Witness (L U V R A B : Layer W) (q a : W) : Prop where
  partner : q ∈ partners V B A
  edge : Link U q a
  outsideQ : q ∉ mandatory U A B
  outsideA : a ∉ mandatory U A B
  notPort : a ∉ ports A B
  block : Blocked L U V R q a

private theorem witness (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (diff : partners U A B ≠ partners V B A) :
    ∃ q a, Witness L U V R A B q a := by
  obtain ⟨q,hq,nq⟩ : ∃ q ∈ partners V B A, q ∉ partners U A B := by
    by_contra no
    have sub : partners V B A ⊆ partners U A B :=
      fun i hi => by_contra fun n => no ⟨i,hi,n⟩
    exact diff (Finset.eq_of_subset_of_card_le sub (by
      rw [partners_card o f,partners_card o.rev f.rev]; omega)).symm
  obtain ⟨_,vq,uq⟩ := partner_active o.rev f.rev hq
  obtain ⟨a,u⟩ := linked uq
  have ua := u.symm.active
  have np : a ∉ ports A B := fun h => nq (mem_neighbours.mpr ⟨a,h,u.symm⟩)
  have na : a ∉ partners U A B := by
    intro h
    obtain ⟨x,hx,g⟩ := mem_neighbours.mp h
    exact vq (front_idle f q ((g.symm.unique u.symm) ▸ hx)).2
  have ia : A.Idle a ∧ B.Idle a :=
    ⟨⟨fun t => np (mem_ports.mpr (.inl t)),fun ⟨_,g⟩ => ua (f.front.left g).2⟩,
      ⟨fun ⟨_,g⟩ => ua (f.front.right g).1,fun t => np (mem_ports.mpr (.inr t))⟩⟩
  have iq := ports_free f uq vq
  exact ⟨q,a,hq,u,
    fun h => (Finset.mem_union.mp h).elim (fun t => uq (front_idle f.rev q t).2) nq,
    fun h => (Finset.mem_union.mp h).elim (fun t => ua (front_idle f.rev a t).2) na,
    np,blocked o f hq u iq.1 iq.2 ia.1 ia.2⟩

omit [Fintype W] in
/-- At equality the extra point is unique. -/
private theorem extra {S T : Finset W} (sub : S ⊆ T) (h : q ∈ T) (n : q ∉ S) :
    S.card + 1 ≤ T.card ∧
    (T.card = S.card + 1 → ∀ a ∈ T, a ∉ S → a = q) := by
  have s : insert q S ⊆ T := Finset.insert_subset_iff.mpr ⟨h,sub⟩
  have c := Finset.card_insert_of_notMem n
  constructor
  · rw [← c]; exact Finset.card_le_card s
  intro eq a ha na
  have e := Finset.eq_of_subset_of_card_le s (by omega)
  rw [← e] at ha
  simpa [na] using ha

private theorem middle (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost+B.cost = 2) (w : Witness L U V R A B q a) :
    3 ≤ (busy U ∩ busy V).card ∧ ((busy U ∩ busy V).card = 3 → V.Idle a) := by
  have h := Finset.mem_inter.mp (partners_sub o.rev f.rev w.partner)
  have t := extra (partners_sub o f) (Finset.mem_inter.mpr h.symm)
    (fun p => w.outsideQ (Finset.mem_union_right _ p))
  rw [partners_card o f,two] at t
  refine ⟨t.1,?_⟩
  intro eq
  by_contra va
  exact w.edge.ne (t.2 eq a
    (Finset.mem_inter.mpr ⟨mem_busy.mpr w.edge.symm.active,mem_busy.mpr va⟩)
    (fun p => w.outsideA (Finset.mem_union_right _ p))).symm

/-- With exactly five positions, the sole nonmandatory position lies on
    the U edge and its L mate must occur in R outside both middle layers. -/
private theorem flank (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost+B.cost = 2) (w : Witness L U V R A B q a) :
    5 ≤ (busy L ∩ (busy U ∪ busy V)).card ∧
    ((busy L ∩ (busy U ∪ busy V)).card = 5 →
      (∀ t ∈ busy L ∩ (busy U ∪ busy V), t ∉ mandatory U A B → t ∈ busy U) ∧
      ∃ b, b ∈ busy L ∧ b ∈ busy R ∧ b ∉ busy U ∪ busy V) := by
  let S := busy L ∩ (busy U ∪ busy V)
  have sub : mandatory U A B ⊆ S := fun _ h => side_set o f (Finset.mem_union_left _ h)
  have qU := mem_busy.mpr w.edge.active
  have aU := mem_busy.mpr w.edge.symm.active
  obtain ⟨z,zL,zU,nz,which⟩ : ∃ z, ¬L.Idle z ∧ z ∈ busy U ∧ z ∉ mandatory U A B ∧
      (z = q ∨ z = a) := by
    by_cases lq : L.Idle q
    · exact ⟨a,w.block.front lq,aU,w.outsideA,.inr rfl⟩
    exact ⟨q,lq,qU,w.outsideQ,.inl rfl⟩
  have zS : z ∈ S := Finset.mem_inter.mpr ⟨mem_busy.mpr zL,Finset.mem_union_left _ zU⟩
  have t := extra sub zS nz
  rw [mandatory_card o f two] at t
  refine ⟨t.1,?_⟩
  intro eq
  have uniq := t.2 eq
  refine ⟨fun i hi ni => (uniq i hi ni).symm ▸ zU,?_⟩
  obtain ⟨b,g⟩ := linked zL
  have bl := mem_busy.mpr g.symm.active
  have nb : b ∉ mandatory U A B := by
    intro h
    have ex : z ∈ exits L U A B :=
      Finset.mem_sdiff.mpr ⟨mem_neighbours.mpr ⟨b,h,g.symm⟩,nz⟩
    have pos := Finset.card_pos.mpr ⟨z,ex⟩
    obtain ⟨c,hc⟩ := exits_even o f two
    have := side_card o f two
    omega
  have out : b ∉ busy U ∪ busy V := fun h =>
    g.ne (uniq b (Finset.mem_inter.mpr ⟨bl,h⟩) nb).symm
  refine ⟨b,bl,mem_busy.mpr ?_,out⟩
  have idle := out
  simp only [Finset.mem_union,mem_busy,not_or,not_not] at idle
  apply w.block.side b _ idle.1 idle.2
  rcases which with rfl|rfl
  · left
    refine ⟨g,?_⟩
    by_contra h
    exact w.edge.ne (uniq a (Finset.mem_inter.mpr
      ⟨mem_busy.mpr h,Finset.mem_union_left _ aU⟩) w.outsideA).symm
  right
  refine ⟨g,?_⟩
  by_contra h
  exact w.edge.ne (uniq q (Finset.mem_inter.mpr
    ⟨mem_busy.mpr h,Finset.mem_union_left _ qU⟩) w.outsideQ)

/- When the middle intersection has size three, it consists exactly of
   the two U partners and q. Thus a is idle in V and must be busy in R.
   At right-side equality the unique extra point would have to be V-busy. -/
theorem different_strong (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost+B.cost = 2) (diff : partners U A B ≠ partners V B A) :
    Overlap L U V R 15 := by
  obtain ⟨q,a,w⟩ := witness o f diff
  obtain ⟨_,_,w'⟩ := witness o.rev f.rev diff.symm
  have m := middle o f two w
  have l := flank o f two w
  have r := flank o.rev f.rev (by omega) w'
  rw [Finset.union_comm (busy V) (busy U)] at r
  have sub : busy R ∩ (busy U ∪ busy V) ⊆ busy R ∩ (busy L ∪ (busy U ∪ busy V)) :=
    fun _ h => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,
      Finset.mem_union_right _ (Finset.mem_inter.mp h).2⟩
  have inc : (busy L ∩ (busy U ∪ busy V)).card = 5 →
      (busy R ∩ (busy U ∪ busy V)).card + 1 ≤
        (busy R ∩ (busy L ∪ (busy U ∪ busy V))).card := by
    intro eq
    obtain ⟨b,bl,br,out⟩ := (l.2 eq).2
    exact (extra sub (Finset.mem_inter.mpr ⟨br,Finset.mem_union_left _ bl⟩)
      (fun h => out (Finset.mem_inter.mp h).2)).1
  have strict : (busy U ∩ busy V).card = 3 → (busy R ∩ (busy U ∪ busy V)).card ≠ 5 := by
    intro eq er
    have va := m.2 eq
    have ra := w.block.back va
    have na : a ∉ mandatory V B A := fun h => (Finset.mem_union.mp h).elim w.notPort
      (fun p => (partner_active o.rev f.rev p).2.1 va)
    exact mem_busy.mp ((r.2 er).1 a (Finset.mem_inter.mpr
      ⟨mem_busy.mpr ra,Finset.mem_union_left _ (mem_busy.mpr w.edge.symm.active)⟩) na) va
  have := Finset.card_le_card sub
  unfold Overlap
  omega

theorem different (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (two : A.cost+B.cost = 2) (diff : partners U A B ≠ partners V B A) :
    Overlap L U V R 14 := by
  exact Nat.le_trans (show 14 ≤ 15 by decide) (different_strong o f two diff)

end Q1Grover.Borrowed.Two
