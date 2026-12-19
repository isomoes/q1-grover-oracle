import Q1Grover.Tradeoff.Tight.Moves

/-! The fork and exchange moves give the local constraints independently
of the amount of overlap. The outer two pairs need not be distinct. -/
namespace Q1Grover.Borrowed.Tradeoff.Tight
open Width Layer Width.Six Two Classical Small

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}
  {x y p q a b : W}

omit [Fintype W] in
theorem Frame.rev (h : Frame L U V R x y p q a b) : Frame R V U L y x q p b a := by
  refine ⟨h.qy.symm,h.pb,h.xp.symm,h.qa,h.xy.symm,h.yp,h.xq,h.pq.symm,
    h.ry,h.uy,h.vx,h.lx,h.rpb,h.lqa,h.ub,h.va,?_,?_,h.vmove,h.umove⟩
  · intro i hi
    obtain ⟨j,g,t,k⟩ := h.right i hi
    exact ⟨j,g,t.symm,k⟩
  intro i hi
  obtain ⟨j,g,t,k⟩ := h.left i hi
  exact ⟨j,g,t.symm,k⟩

private theorem fork (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (e : A.gate x y) (g : U.gate x p) (i : W) (hi : i = y ∨ i = p) :
    ∃ j, Link L i j ∧ (¬U.Idle j ∨ ¬V.Idle j) ∧ j ≠ y ∧ j ≠ p := by
  have t : ¬L.Idle i := by
    rcases hi with rfl|rfl
    · exact GateBound.Tight.leftA o.tight f e
    exact GateBound.Tight.partnerA o.tight f e g
  obtain ⟨j,h⟩ := linked t
  refine ⟨j,h,?_,?_⟩
  · by_cases u : U.Idle j
    · exact .inr fun v => fork_mate o f e g (hi.imp (fun z => z ▸ h) (fun z => z ▸ h)) u v
    exact .inl u
  rcases hi with rfl|rfl
  · exact ⟨h.ne.symm,by rintro rfl; exact fork_pair o f e g h⟩
  exact ⟨by rintro rfl; exact fork_pair o f e g h.symm,h.ne.symm⟩

private theorem zeroIdle (z : B.cost = 0) (i : W) : B.Idle i := by
  by_contra h
  have t := Finset.card_pos.mpr ⟨i,mem_busy.mpr h⟩
  rw [busy_card,z] at t
  omega

def RelayFrame (L U V R A B : Layer W) : Prop :=
  ∃ x y p q a b : W, Frame L U V R x y p q a b ∧
    ∀ ⦃i j⦄, A.gate i j ∨ B.gate i j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)

private theorem forward (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (m : MiddleMin D L U V R A B) (one : A.cost + B.cost = 1) (pos : 0 < A.cost) :
    RelayFrame L U V R A B := by
  obtain ⟨⟨x,y⟩,he⟩ := Finset.card_pos.mp pos
  have e : A.gate x y := mem_edges.mp he
  have s := single_of_cost (by omega : A.cost ≤ 1) e
  have z := zeroIdle (by omega : B.cost = 0)
  obtain ⟨p,g⟩ := Minimal.occupiedA (GateBound.Tight.minimal o.tight) f e
  obtain ⟨q,v⟩ := Minimal.occupiedB (GateBound.Tight.minimal (Optimal.tight o.rev)) f.rev e
  have pq : p ≠ q := fun eq => fork_shared o f e g (eq.symm ▸ v)
  have uy := (f.front.left e).2
  have vx := (f.back.right e).1
  have xp : Link U x p := .inl g
  have qy : Link V q y := .inl v
  have vp := GateBound.Tight.partnerAV o.tight f e g
  have uq := GateBound.Tight.partnerBV (Optimal.tight o.rev) f.rev e v
  obtain ⟨a,qa⟩ := linked uq
  obtain ⟨b,pb⟩ := linked vp
  have xq : x ≠ q := by rintro rfl; exact qy.active vx
  have yp : y ≠ p := by rintro rfl; exact xp.symm.active uy
  have xa : x ≠ a := by rintro rfl; exact pq (xp.unique qa.symm)
  have ya : y ≠ a := by rintro rfl; exact qa.symm.active uy
  have xb : x ≠ b := by rintro rfl; exact pb.symm.active vx
  have yb : y ≠ b := by rintro rfl; exact pq (pb.symm.unique qy.symm)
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
  refine ⟨x,y,p,q,a,b,⟨xp,qa,qy,pb,ne e,xq,yp,pq,(f.outerA e).1,vx,uy,(f.outerA e).2,
    fun ⟨i,j⟩ => exchange_free o f e v qa aq (z q) aa (z a) i j,
    fun ⟨i,j⟩ => exchange_free od fd ed gd bd ap zp ai zb (idleDual.mpr i) (idleDual.mpr j),
    fun ⟨i,j⟩ => exchange_back o f e v qa aq (z q) aa (z a) i j,
    fun ⟨i,j⟩ => exchange_back od fd ed gd bd ap zp ai zb (idleDual.mpr i) (idleDual.mpr j),
    fork o f e g,?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,h,t,k⟩ := fork od fd ed (show V.dual.gate y q from v) i hi
    exact ⟨j,dualLink.mp h,t.symm.imp (mt idleDual.mpr) (mt idleDual.mpr),k⟩
  · intro i j h ix jx
    have iy : i ≠ y := by rintro rfl; exact h.active uy
    have jy : j ≠ y := by rintro rfl; exact h.symm.active uy
    exact noMove o f m (s.idle ix iy) (z i) (s.idle jx jy) (z j) h
  · intro i j h iy jy
    have ix : i ≠ x := by rintro rfl; exact h.active vx
    have jx : j ≠ x := by rintro rfl; exact h.symm.active vx
    exact noMove o.rev f.rev m.rev (z i) (s.idle ix iy) (z j) (s.idle jx jy) h
  rintro i j (h|h)
  · exact .inl (s.uniq h)
  exact ((z i).1 ⟨j,h⟩).elim

theorem localFrame (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (m : MiddleMin D L U V R A B) (one : A.cost + B.cost = 1) :
    RelayFrame L U V R A B := by
  by_cases pos : 0 < A.cost
  · exact forward o f m one pos
  obtain ⟨x,y,p,q,a,b,h,ports⟩ := forward o.rev f.rev m.rev (by omega) (by omega)
  exact ⟨y,x,q,p,b,a,h.rev,fun _ _ g => (ports g.symm).symm⟩

end Q1Grover.Borrowed.Tradeoff.Tight
