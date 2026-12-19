import Q1Grover.BorrowedCoverage
import Q1Grover.BorrowedSmall
import Q1Grover.BorrowedDual

namespace Q1Grover.Borrowed.One
open Layer Width Small Classical

variable {W : Type} {D : W → Prop} {L U V R E H : Layer W} {x y p a : W}

theorem atom (n : x ≠ y) : Single (single x y n) x y :=
  ⟨⟨rfl,rfl⟩,fun _ _ h => h⟩

theorem dropIdle (a : W) (h : U.Idle x) : (del U a).Idle x :=
  ⟨fun ⟨_,g⟩ => h.1 ⟨_,g.1⟩,fun ⟨_,g⟩ => h.2 ⟨_,g.1⟩⟩

theorem joinIdle {z : L.Apart U} (h : L.Idle x) (k : U.Idle x) : (L.join U z).Idle x :=
  ⟨fun ⟨_,g⟩ => g.elim (fun t => h.1 ⟨_,t⟩) (fun t => k.1 ⟨_,t⟩),
   fun ⟨_,g⟩ => g.elim (fun t => h.2 ⟨_,t⟩) (fun t => k.2 ⟨_,t⟩)⟩

private theorem repair (xy : x ≠ y) (ya : y ≠ a) (xa : x ≠ a) (s : State W) :
    (single x y xy).act ((single y a ya).act s) =
    (single x a xa).act ((single y a ya).act ((single x y xy).act s)) := by
  funext i
  by_cases h : i = a
  · subst i
    simp [(atom xy).act,(atom ya).act,(atom xa).act,xa,xy,ya.symm]
  simp [(atom xy).act,(atom ya).act,(atom xa).act,h,ya,xa]

private theorem triangle (xy : x ≠ y) (yp : y ≠ p) (xp : x ≠ p) (s : State W) :
    (single x p xp).act ((single x y xy).act ((single y p yp).act s)) =
    (single y p yp).act ((single x y xy).act s) := by
  funext i
  by_cases h : i = p
  · subst i
    simp [(atom xy).act,(atom yp).act,(atom xp).act,xp,xy,yp.symm]
  simp [(atom xy).act,(atom yp).act,(atom xp).act,h,yp,xp]

variable [Fintype W]

/-- No data-only implementation at the given expanded cost. -/
def Block (D : W → Prop) (g : Nat) (F : State W → State W) : Prop :=
  ∀ {X Y Z T : Layer W}, Only D X → Only D Y → Only D Z → Only D T →
    X.cost + Y.cost + Z.cost + T.cost ≤ g → (∀ s, F s = run X Y Z T s) → False

/-- Detach x→p from U. The two gates with source x now play symmetric roles. -/
structure Fork (D : W → Prop) (L H V R : Layer W) (x y p : W) : Prop where
  l : Only D L
  h : Only D H
  v : Only D V
  r : Only D R
  dx : D x
  dy : D y
  dp : D p
  xy : x ≠ y
  xp : x ≠ p
  yp : y ≠ p
  lx : L.Idle x
  hx : H.Idle x
  hy : H.Idle y
  hp : H.Idle p
  vx : V.Idle x
  no : Block D (L.cost + H.cost + V.cost + R.cost + 5) (fun s =>
    R.act (V.act ((single x p xp).act ((single x y xy).act (H.act (L.act s))))))

namespace Fork
variable (f : Fork D L H V R x y p)
include f

theorem swap : Fork D L H V R x p y := by
  refine ⟨f.l,f.h,f.v,f.r,f.dx,f.dp,f.dy,f.xp,f.xy,f.yp.symm,f.lx,f.hx,f.hp,f.hy,f.vx,?_⟩
  intro X Y Z T l u v r c eq
  apply f.no l u v r c
  intro s
  rw [← eq]
  exact congrArg R.act (congrArg V.act ((atom f.xp).slide
    (fun ⟨_,g⟩ => f.xy g.2) (fun ⟨_,g⟩ => f.xp g.1.symm) _))

theorem paired (g : L.gate y p) : False := by
  have z := space f.xy (dropIdle y f.lx) (freed g).1
  have w := space (ne g) f.hy f.hp
  have d : Only D (del L y) := f.l.filter _
  apply f.no (d.join (h := z) (oneOnly _ ⟨f.dx,f.dy⟩))
    (f.h.join (h := w) (oneOnly _ (f.l g))) f.v f.r
  · rw [addCost,addCost,delCost g]; omega
  intro s
  dsimp only
  rw [run,join_act,join_act,peel g,← apartAct w,triangle,
    apartAct (space f.xy f.hx f.hy)]

theorem incoming (g : L.gate a y) (ha : H.Idle a) : False := by
  have z := space f.xy (dropIdle a f.lx) (freed g).2
  have w := space (ne g) ha f.hy
  have d : Only D (del L a) := f.l.filter _
  have t := space f.xp f.hx f.hp
  have ax : a ≠ x := fun e => f.lx.1 ⟨_,e ▸ g⟩
  have ap : a ≠ p := by
    intro e
    subst a
    exact f.swap.paired g
  have j := space (ne g) (joinIdle (z := t) ha ((atom f.xp).idle ax ap))
    (joinIdle (z := t) f.hy ((atom f.xp).idle f.xy.symm f.yp))
  apply f.no (d.join (h := z) (oneOnly _ ⟨f.dx,f.dy⟩))
    ((f.h.join (h := t) (oneOnly _ ⟨f.dx,f.dp⟩)).join (h := j) (oneOnly _ (f.l g))) f.v f.r
  · rw [addCost,addCost,addCost,delCost g]; omega
  intro s
  dsimp only
  rw [run,join_act,apartAct j,join_act,join_act,peel g,← apartAct w,
    (atom f.xy).slide (fun ⟨_,b⟩ => f.xy b.2) (fun ⟨_,b⟩ => ne g b.1.symm),
    apartAct (space f.xy f.hx f.hy),apartAct w]

theorem outgoing (g : L.gate y a) (ha : H.Idle a) (va : V.Idle a) : False := by
  have z := space f.xy (dropIdle y f.lx) (freed g).1
  have w := space (ne g) f.hy ha
  have d : Only D (del L y) := f.l.filter _
  have t := space f.xp f.hx f.hp
  have xa : x ≠ a := fun e => f.lx.2 ⟨_,e.symm ▸ g⟩
  have ap : a ≠ p := fun e => f.paired (e ▸ g)
  have j := space (ne g) (joinIdle (z := t) f.hy ((atom f.xp).idle f.xy.symm f.yp))
    (joinIdle (z := t) ha ((atom f.xp).idle xa.symm ap))
  have k := space xa f.vx va
  apply f.no (d.join (h := z) (oneOnly _ ⟨f.dx,f.dy⟩))
    ((f.h.join (h := t) (oneOnly _ ⟨f.dx,f.dp⟩)).join (h := j) (oneOnly _ (f.l g)))
    (f.v.join (h := k) (oneOnly _ ⟨f.dx,(f.l g).2⟩)) f.r
  · rw [addCost,addCost,addCost,addCost,delCost g]; omega
  intro s
  dsimp only
  rw [run,join_act,apartAct k,join_act,apartAct j,join_act,join_act,peel g,
    ← apartAct w,repair _ _ xa,
    (atom f.xp).slide (fun ⟨_,b⟩ => xa b.2) (fun ⟨_,b⟩ => f.xp b.1.symm),
    apartAct (space f.xy f.hx f.hy),apartAct w]

private theorem mate (ly : ¬L.Idle y) :
    ∃ a, (L.gate y a ∨ L.gate a y) ∧ a ≠ y ∧ a ≠ p ∧
      a ∈ busy L ∧ (¬H.Idle a ∨ ¬V.Idle a) := by
  by_cases s : L.Source y
  · obtain ⟨a,g⟩ := s
    exact ⟨a,.inl g,(ne g).symm,fun e => f.paired (e ▸ g),
      mem_busy.mpr fun i => i.2 ⟨_,g⟩,or_iff_not_imp_left.mpr fun h => f.outgoing g (not_not.mp h)⟩
  obtain ⟨a,g⟩ := Classical.byContradiction (fun h => ly ⟨s,h⟩)
  exact ⟨a,.inr g,ne g,fun e => f.swap.paired (e ▸ g),
    mem_busy.mpr fun i => i.1 ⟨_,g⟩,.inl (f.incoming g)⟩

theorem overlap (ly : ¬L.Idle y) (lp : ¬L.Idle p) (vy : ¬V.Idle y)
    (up : ¬U.Idle p) (sub : ∀ a, U.Idle a → H.Idle a) :
    4 ≤ (busy L ∩ (busy U ∪ busy V)).card := by
  obtain ⟨a,ga,ay,ap,la,ma⟩ := f.mate ly
  obtain ⟨b,gb,bp,by',lb,mb⟩ := f.swap.mate lp
  have ab : a ≠ b := by
    rintro rfl
    rcases ga with g|g <;> rcases gb with h|h
    · exact f.yp (L.in_eq g h)
    · exact L.separate g h
    · exact L.separate h g
    · exact f.yp (L.out_eq g h)
  have lift (i) (h : ¬H.Idle i ∨ ¬V.Idle i) : i ∈ busy U ∪ busy V := by
    rw [Finset.mem_union,mem_busy,mem_busy]
    exact h.imp (mt (sub i)) id
  have inc : ({a,b,y,p} : Finset W) ⊆ busy L ∩ (busy U ∪ busy V) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [Finset.mem_inter]
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨la,lift _ ma⟩
    · exact ⟨lb,lift _ mb⟩
    · exact ⟨mem_busy.mpr ly,Finset.mem_union_right _ (mem_busy.mpr vy)⟩
    · exact ⟨mem_busy.mpr lp,Finset.mem_union_left _ (mem_busy.mpr up)⟩
  simpa [ab,ay,ap,by',bp,f.yp] using Finset.card_le_card inc

end Fork
end Q1Grover.Borrowed.One
