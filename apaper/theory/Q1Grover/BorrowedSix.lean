import Q1Grover.BorrowedSixPartners

/-! A best form on six data wires has at most one relay. Two would give
one of the certified four-layer data circuits. -/
namespace Q1Grover.Borrowed.Width
open Layer
namespace Six

variable {W : Type} {D : W → Prop} {L U V R A B E : Layer W}
  {x y z w p q a b : W} {t : Bool}

theorem arrow_gate {e : I → W} {i j : I} (h : Arrow U t (e i) (e j)) :
    U.gate (e (dir t i j).1) (e (dir t i j).2) := by
  cases t <;> exact h

theorem back_gate {e : I → W} {i j : I} (h : Arrow V (!t) (e j) (e i)) :
    V.gate (e (dir t i j).1) (e (dir t i j).2) := by
  cases t <;> exact h

/-- Read off the five input matchings in the coordinate order of the
certificate. Reverse halves use the complementary orientation bit. -/
theorem pack (f : Frame D (coords x z y w p q))
    (l : Only D L) (u : Only D U) (v : Only D V) (r : Only D R) (e : Only D E)
    (g : E.gate x y) (h : Arrow E t z w) (ip : E.Idle p) (iq : E.Idle q)
    (s : Half D L U A B false x y p) (d : Half D L U A B t z w q)
    (j : Half D R V B A true y x a) (k : Half D R V B A (!t) w z b)
    (perm : (a = p ∧ b = q) ∨ (a = q ∧ b = p)) :
    ∃ P Q S T, Only D P ∧ Only D Q ∧ Only D S ∧ Only D T ∧
      ∀ st, R.act (V.act (E.act (U.act (L.act st)))) = run P Q S T st := by
  let c := coords x z y w p q
  have busy : ¬R.Idle p := by
    rcases perm with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact j.outer
    · exact k.outer
  obtain ⟨ls,hl⟩ : ∃ ls, Reads c L (left ls) :=
    read_outer (a := 2) (b := 3) (c := 4) (d := 5) f l
      (by intro i; fin_cases i <;> simp [c,coords,s.free,d.free])
      s.busy d.busy s.outer (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  obtain ⟨rs,hr⟩ : ∃ rs, Reads c R (right rs) :=
    read_outer (a := 0) (b := 1) (c := 4) (d := 5) f r
      (by intro i; fin_cases i <;> simp [c,coords,j.free,k.free])
      j.busy k.busy busy (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hu : Reads c U (front t) :=
    read_dirs (a := 0) (b := 4) (c := 1) (d := 5) f false t s.gate
      (arrow_gate (e := c) (i := 1) (j := 5) d.gate)
      (by intro i; fin_cases i <;> simp [coords,s.middle,d.middle])
      (by decide) (by decide) (by decide) (by decide)
  have he : Reads c E (extra t) :=
    read_dirs (a := 0) (b := 2) (c := 1) (d := 3) f false t g
      (arrow_gate (e := c) (i := 1) (j := 3) h)
      (by intro i; fin_cases i <;> simp [coords,ip,iq])
      (by decide) (by decide) (by decide) (by decide)
  have hv : ∃ swap, Reads c V (back t swap) := by
    rcases perm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨false,read_dirs (a := 4) (b := 2) (c := 5) (d := 3) f false t j.gate
        (back_gate (e := c) (i := 5) (j := 3) (t := t) k.gate)
        (by intro i; fin_cases i <;> simp [coords,j.middle,k.middle])
        (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨true,read_dirs (a := 5) (b := 2) (c := 4) (d := 3) f false t j.gate
        (back_gate (e := c) (i := 4) (j := 3) (t := t) k.gate)
        (by intro i; fin_cases i <;> simp [coords,j.middle,k.middle])
        (by decide) (by decide) (by decide) (by decide)⟩
  obtain ⟨_,hv⟩ := hv
  exact resynthesize f l u v r e hl hu he hv hr

theorem zero_form (l : Only D L) (u : Only D U) (v : Only D V) (r : Only D R) :
    Form D L U V R empty empty := by
  exact ⟨l,u,v,r,fun _ _ h => False.elim h,fun _ _ h => False.elim h,
    fun _ _ _ h => False.elim h,fun _ _ _ h => False.elim h,
    fun _ _ h => False.elim h,fun _ _ h => False.elim h,
    ⟨fun _ _ h => False.elim h,fun _ _ h => False.elim h⟩,
    ⟨fun _ _ h => False.elim h,fun _ _ h => False.elim h⟩⟩

variable [Fintype W]

theorem impossible (m : Best D L U V R A B) (f : Form D L U V R A B)
    (n : dataCount D = 6) (g : A.gate x y) (h : RelayEdge A B t z w) (xz : x ≠ z) :
    False := by
  have ap := Minimal.apart m.minimal f
  let M := A.join B ap
  have only : Only D M := f.a.join f.b
  have mg : M.gate x y := .inl g
  have mh : Arrow M t z w := by
    cases t
    · exact Or.inl h
    · exact Or.inr h
  have gl : Link M x y := .inl mg
  have hl := mh.link
  obtain ⟨p,s⟩ := half m f (t := false) (x := x) (y := y) g
  obtain ⟨q,d⟩ := half m f h
  obtain ⟨a,j⟩ := half m.rev f.rev (t := true) (x := y) (y := x) g
  obtain ⟨b,k⟩ := half m.rev f.rev h.rev
  have pq : p ≠ q := by
    rintro rfl
    exact xz (s.gate.link.symm.unique d.gate.link.symm)
  have xw : x ≠ w := by rintro rfl; exact d.busy s.free
  have ab : a ≠ b := by
    rintro rfl
    have yw := j.gate.link.symm.unique k.gate.link.symm
    subst w
    exact xz (gl.symm.unique hl.symm)
  have data : D z ∧ D w := hl.elim (fun t => only t) (fun t => (only t).symm)
  have inj := distinct gl hl xz (s.idle ap) (d.idle ap) pq xw
  have fr := frame n inj (f.a g).1 data.1 (f.a g).2 data.2 s.data d.data
  have perm := partners fr gl hl j.data k.data (j.idleRev ap) (k.idleRev ap) ab
  obtain ⟨P,Q,S,T,l,u,v,r,eq⟩ :=
    pack fr f.l f.u f.v f.r only mg mh (s.idle ap) (d.idle ap) s d j k perm
  have le := m (zero_form l u v r) (by
    funext st
    simpa only [full,run,M,join_act,empty_act] using eq st)
  have zero : (empty : Layer W).cost = 0 := by simp [cost,edges,empty]
  have pos := delCost g
  omega

theorem firstA (m : Best D L U V R A B) (f : Form D L U V R A B)
    (n : dataCount D = 6) (gt : 1 < A.cost + B.cost) (pos : 0 < A.cost) : False := by
  obtain ⟨⟨x,y⟩,h⟩ := Finset.card_pos.mp pos
  have g : A.gate x y := mem_edges.mp h
  by_cases b : 0 < B.cost
  · obtain ⟨⟨w,z⟩,hb⟩ := Finset.card_pos.mp b
    have t : B.gate w z := mem_edges.mp hb
    exact impossible m f n g (z := z) (w := w) (t := true) t
      (by rintro rfl; exact f.ba t g)
  have sz := delCost g
  have rem : 0 < (del A x).cost := by omega
  obtain ⟨⟨z,w⟩,hd⟩ := Finset.card_pos.mp rem
  have t : (del A x).gate z w := mem_edges.mp hd
  exact impossible m f n g (z := z) (w := w) (t := false) t.1 (Ne.symm t.2)

end Six

theorem Best.six {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}
    (m : Best D L U V R A B) (f : Form D L U V R A B) (n : dataCount D = 6) :
    A.cost + B.cost ≤ 1 := by
  by_contra h
  by_cases a : 0 < A.cost
  · exact Six.firstA m f n (by omega) a
  exact Six.firstA m.rev f.rev n (by omega) (by omega)

end Q1Grover.Borrowed.Width
