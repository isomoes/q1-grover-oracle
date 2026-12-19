import Q1Grover.BorrowedAllocation

/-! Four data wires suffice to rule out a depth separation for a normal
form with at most one extra gate. The reduction to that budget is separate. -/

namespace Q1Grover.Borrowed.Small
open Layer Classical

variable {W : Type} {D : W → Prop} {L U V R A B M : Layer W} {x y p q : W}

structure Single (M : Layer W) (x y : W) : Prop where
  gate : M.gate x y
  uniq : ∀ ⦃i j⦄, M.gate i j → i = x ∧ j = y

theorem Single.apart (a : Single A x y) (hx : M.Idle x) (hy : M.Idle y) :
    M.Apart A := by
  intro i j g
  obtain ⟨rfl,rfl⟩ := a.uniq g
  exact ⟨hx,hy⟩

theorem Single.idle (a : Single A x y) (hx : p ≠ x) (hy : p ≠ y) : A.Idle p :=
  ⟨fun ⟨_,g⟩ => hx (a.uniq g).1,fun ⟨_,g⟩ => hy (a.uniq g).2⟩

theorem Single.slide (a : Single A x y) (hx : ¬M.Target x) (hy : ¬M.Source y)
    (s : State W) : A.act (M.act s) = M.act (A.act s) := by
  apply commute
  · intro i j k f g
    exact hx ⟨i,(a.uniq g).1 ▸ f⟩
  intro i j k f g
  exact hy ⟨k,(a.uniq f).2 ▸ g⟩

theorem Single.act (a : Single A x y) (s : State W) (i : W) :
    A.act s i = if i = y then s y ^^ s x else s i := by
  split
  · subst i
    exact hit a.gate s
  · rename_i h
    exact keep (fun ⟨_,f⟩ => h (a.uniq f).2) s

section Finite
variable [Fintype W]

theorem single_of_cost (h : A.cost ≤ 1) (g : A.gate x y) : Single A x y := by
  refine ⟨g,?_⟩
  intro i j f
  have eq : (i,j) = (x,y) := Finset.card_le_one.mp h _ (mem_edges.mpr f) _ (mem_edges.mpr g)
  exact Prod.mk.inj eq

/-- A second gate would give four distinct endpoints besides the idle wire. -/
theorem single_of_idle (size : (Finset.univ.filter D).card ≤ 4) (m : Only D M)
    (dp : D p) (hp : M.Idle p) (g : M.gate x y) : Single M x y := by
  refine ⟨g,?_⟩
  intro i j f
  by_cases ix : i = x
  · exact ⟨ix,M.out_eq (ix ▸ f) g⟩
  have jy : j ≠ y := fun e => ix (M.in_eq (e ▸ f) g)
  have iy : i ≠ y := fun e => M.separate g (e ▸ f)
  have jx : j ≠ x := fun e => M.separate (e ▸ f) g
  have pi : p ≠ i := fun e => hp.1 ⟨_,e.symm ▸ f⟩
  have pj : p ≠ j := fun e => hp.2 ⟨_,e.symm ▸ f⟩
  have px : p ≠ x := fun e => hp.1 ⟨_,e.symm ▸ g⟩
  have py : p ≠ y := fun e => hp.2 ⟨_,e.symm ▸ g⟩
  have sub : ({p,i,j,x,y} : Finset W) ⊆ Finset.univ.filter D := by
    simp [Finset.insert_subset_iff,dp,(m f).1,(m f).2,(m g).1,(m g).2]
  have bound := (Finset.card_le_card sub).trans size
  simp [pi,pj,px,py,ix,iy,jx,jy,Layer.ne f,Layer.ne g] at bound

theorem zero_act (h : A.cost = 0) (s : State W) : A.act s = s := by
  funext j
  apply keep
  rintro ⟨i,f⟩
  have pos : 0 < A.cost := Finset.card_pos.mpr ⟨(i,j),mem_edges.mpr f⟩
  omega

end Finite

/-- A shared partner lets the two middle gates exchange places, absorbing E. -/
theorem shared (u : Single U x p) (a : Single A x y) (v : Single V p y)
    (s : State W) : V.act (A.act (U.act s)) = U.act (V.act s) := by
  have xp := Layer.ne u.gate
  have py := Layer.ne v.gate
  have xy := Layer.ne a.gate
  funext i
  by_cases h : i = y
  · subst i
    simp [u.act,a.act,v.act,xp,py,py.symm,Bool.xor_comm,Bool.xor_left_comm]
  simp [u.act,a.act,v.act,h,py,xy]

/-- Last orientation: L is y→p and R is q→x. The last slot is empty. -/
theorem corner (l : Single L y p) (u : Single U x p) (a : Single A x y)
    (v : Single V q y) (r : Single R q x) (pq : p ≠ q)
    (s : State W) : R.act (V.act (A.act (U.act (L.act s)))) =
      A.act (R.act (L.act (U.act s))) := by
  have xp := Layer.ne u.gate
  have yp := Layer.ne l.gate
  have qy := Layer.ne v.gate
  have xy := Layer.ne a.gate
  funext i
  by_cases ix : i = x
  · subst i
    simp [l.act,u.act,a.act,v.act,r.act,xp,qy,xy,pq.symm]
  by_cases iy : i = y
  · subst i
    simp [l.act,u.act,a.act,v.act,r.act,xp,yp,qy,pq.symm,ix]
  simp [l.act,u.act,a.act,v.act,r.act,ix,iy,xp,yp,Bool.xor_comm,Bool.xor_left_comm]
  split <;> simp_all only

variable [Fintype W]

/-- One extra gate in the forward orientation. In the blocked case the
idle endpoints in the table force U and V to be singletons. -/
theorem forward (size : (Finset.univ.filter D).card ≤ 4)
    (l : Only D L) (u : Only D U) (v : Only D V) (r : Only D R)
    (a : Only D A) (fit : RowFits A L U V R) (budget : A.cost ≤ 1) :
    ∃ P Q S T : Layer W, Only D P ∧ Only D Q ∧ Only D S ∧ Only D T ∧
      ∀ s, run P Q S T s = R.act (V.act (A.act (U.act (L.act s)))) := by
  by_cases z : A.cost = 0
  · exact ⟨_,_,_,_,l,u,v,r,fun s => by rw [zero_act z]; rfl⟩
  obtain ⟨⟨x,y⟩,f⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero z : 0 < A.edges.card)
  have g : A.gate x y := mem_edges.mp f
  have e := single_of_cost budget g
  obtain ⟨dx,dy⟩ := a g
  obtain ⟨⟨lx,vx,ux⟩,uy,ry,vy⟩ := fit g
  by_cases sx : U.Source x
  case neg =>
    exact ⟨_,_,_,_,l,u.join (h := e.apart ⟨sx,ux⟩ uy) a,v,r,
      fun s => by rw [run,join_act]⟩
  by_cases ty : V.Target y
  case neg =>
    exact ⟨_,_,_,_,l,u,a.join (h := (e.apart vx ⟨vy,ty⟩).symm) v,r,
      fun s => by rw [run,join_act]⟩
  obtain ⟨p,gu⟩ := sx
  obtain ⟨q,gv⟩ := ty
  have P := single_of_idle size u dy uy gu
  have Q := single_of_idle size v dx vx gv
  by_cases pq : p = q
  · subst q
    exact ⟨_,_,_,_,l,v,u,r,fun s => by rw [run,shared P e Q]⟩
  have py : p ≠ y := fun h => uy.2 ⟨_,h ▸ gu⟩
  have qx : q ≠ x := fun h => vx.1 ⟨_,h ▸ gv⟩
  have xy := Layer.ne g
  have together := Q.apart (P.idle qx (Ne.symm pq)) (P.idle xy.symm py.symm)
  -- Moving E past both left layers or both right layers frees a slot.
  by_cases sy : L.Source y
  case neg =>
    refine ⟨_,_,_,_,a,l,u.join (h := together) v,r,?_⟩
    intro s
    rw [run,join_act,e.slide ux uy.1,e.slide lx.2 sy]
  by_cases tx : R.Target x
  case neg =>
    refine ⟨_,_,_,_,l,u.join (h := together) v,r,a,?_⟩
    intro s
    rw [run,join_act,e.slide tx ry.1,e.slide vx.2 vy]
  obtain ⟨t,gl⟩ := sy
  obtain ⟨w,gr⟩ := tx
  have H := single_of_idle size l dx lx gl
  have K := single_of_idle size r dy ry gr
  -- Otherwise merge a middle gate into the adjacent outer layer if possible.
  by_cases pt : p = t
  case neg =>
    exact ⟨_,_,_,_,l.join (h := P.apart lx (H.idle py pt)) u,a,v,r,
      fun s => by rw [run,join_act]⟩
  by_cases qw : q = w
  case neg =>
    exact ⟨_,_,_,_,l,u,a,v.join (h := (Q.apart (K.idle qw qx) ry).symm) r,
      fun s => by rw [run,join_act]⟩
  subst t w
  have lr := K.apart (H.idle (Layer.ne gv) (Ne.symm pq)) (H.idle xy (Layer.ne gu))
  have nil : Only D (empty : Layer W) := fun _ _ h => False.elim h
  exact ⟨_,_,_,_,u,l.join (h := lr) r,a,nil,
    fun s => by rw [run,empty_act,join_act,corner H P e Q K pq]⟩

/-- Section 6: at most four data wires and one remaining extra gate.
No assumption on how the six matchings were obtained is needed. -/
theorem four_data (size : (Finset.univ.filter D).card ≤ 4)
    (l : Only D L) (u : Only D U) (v : Only D V) (r : Only D R)
    (a : Only D A) (b : Only D B)
    (fa : RowFits A L U V R) (fb : RowFits B R V U L)
    (budget : A.cost + B.cost ≤ 1) :
    ∃ P Q S T : Layer W, Only D P ∧ Only D Q ∧ Only D S ∧ Only D T ∧
      ∀ s, run P Q S T s = R.act (V.act (B.act (A.act (U.act (L.act s))))) := by
  by_cases z : B.cost = 0
  · simp only [zero_act z]
    exact forward size l u v r a fa (by omega)
  have az : A.cost = 0 := by omega
  obtain ⟨P,Q,S,T,hp,hq,hs,ht,eq⟩ := forward size r v u l b fb (by omega)
  refine ⟨_,_,_,_,ht,hs,hq,hp,?_⟩
  intro s
  rw [zero_act az]
  have back := eq (R.act (V.act (B.act (U.act (L.act s)))))
  simp only [inv] at back
  exact (congrArg (run T S Q P) back.symm).trans (undo P Q S T _)

end Q1Grover.Borrowed.Small
