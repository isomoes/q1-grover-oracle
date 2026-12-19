import Q1Grover.BorrowedOptimal

/-! Local changes away from the endpoints of all surviving relays. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Width.Six One

namespace ForkMove
variable {W : Type} {D : W → Prop} {L U V R A B X Y Z : Layer W} {x y p z : W}

def Free (D : W → Prop) (A B : Layer W) (x : W) := D x ∧ A.Idle x ∧ B.Idle x

def Edit (D : W → Prop) (A B L X : Layer W) :=
  ∀ ⦃i j⦄, X.gate i j → L.gate i j ∨ (Free D A B i ∧ Free D A B j)

theorem keep : Edit D A B L L := fun _ _ g => .inl g

theorem drop (i : W) : Edit D A B L (del L i) := fun _ _ g => .inl g.1

theorem Edit.add (h : Edit D A B L X) {n : x ≠ y} (w : X.Apart (single x y n))
    (a : Free D A B x) (b : Free D A B y) : Edit D A B L (X.join _ w) := by
  rintro _ _ (g|⟨rfl,rfl⟩)
  · exact h g
  exact .inr ⟨a,b⟩

private theorem Edit.only (e : Edit D A B L X) (l : Only D L) : Only D X := by
  intro i j g
  exact (e g).elim (fun t => l t) (fun t => ⟨t.1.1,t.2.1⟩)

private theorem Edit.idle (e : Edit D A B L X) (a : ¬Free D A B x) (l : L.Idle x) :
    X.Idle x := by
  constructor
  · rintro ⟨_,g⟩
    exact (e g).elim (fun t => l.1 ⟨_,t⟩) (fun t => a t.1)
  rintro ⟨_,g⟩
  exact (e g).elim (fun t => l.2 ⟨_,t⟩) (fun t => a t.2)

private theorem Edit.slot (e : Edit D A B U Y) (s : Slot U A B) : Slot Y A B := by
  constructor
  · intro i j g
    refine ⟨?_,e.idle (fun h => h.2.1.2 ⟨_,g⟩) (s.left g).2⟩
    rintro ⟨_,b⟩
    exact (e b).elim (fun t => (s.left g).1 ⟨_,t⟩) (fun t => t.2.2.1.1 ⟨_,g⟩)
  intro i j g
  refine ⟨e.idle (fun h => h.2.2.1 ⟨_,g⟩) (s.right g).1,?_⟩
  rintro ⟨_,b⟩
  exact (e b).elim (fun t => (s.right g).2 ⟨_,t⟩) (fun t => t.1.2.2.2 ⟨_,g⟩)

theorem changeForm (f : Form D L U V R A B) (l : Edit D A B L X)
    (u : Edit D A B U Y) (v : Edit D A B V Z) : Form D X Y Z R A B := by
  have back : Edit D B A V Z := by
    intro i j g
    exact (v g).imp id fun ⟨a,b⟩ => ⟨⟨a.1,a.2.symm⟩,⟨b.1,b.2.symm⟩⟩
  exact { f with
    l := l.only f.l
    u := u.only f.u
    v := v.only f.v
    front := u.slot f.front
    back := back.slot f.back
    outerA := fun _ _ g =>
      ⟨l.idle (fun h => h.2.1.1 ⟨_,g⟩) (f.outerA g).1,(f.outerA g).2⟩
    outerB := fun _ _ g =>
      ⟨(f.outerB g).1,l.idle (fun h => h.2.2.2 ⟨_,g⟩) (f.outerB g).2⟩ }

noncomputable def mid (A B : Layer W) (s : State W) := B.act (A.act s)

theorem slide {n : x ≠ y} (a : Free D A B x) (b : Free D A B y) (s : State W) :
    (single x y n).act (mid A B s) = mid A B ((single x y n).act s) := by
  rw [mid,mid,apartAct (space n a.2.2 b.2.2),apartAct (space n a.2.1 b.2.1)]

variable [Fintype W]

/-- The two detached fanout gates cost five before the rewrite: one data
gate and one expanded relay. All other relays stay in the middle. -/
structure Fork (D : W → Prop) (L U V A B : Layer W) (x y p : W) : Prop where
  fx : Free D A B x
  fy : Free D A B y
  fp : Free D A B p
  xy : x ≠ y
  xp : x ≠ p
  yp : y ≠ p
  lx : L.Idle x
  ux : U.Idle x
  uy : U.Idle y
  up : U.Idle p
  vx : V.Idle x
  no : ∀ {X Y Z : Layer W}, Edit D A B L X → Edit D A B U Y → Edit D A B V Z →
    X.cost + Y.cost + Z.cost ≤ L.cost + U.cost + V.cost + 5 →
    (∀ s, V.act (mid A B ((single x p xp).act ((single x y xy).act (U.act (L.act s))))) =
      Z.act (mid A B (Y.act (X.act s)))) → False

theorem detach (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (g : A.gate x y) (u : U.gate x p) : Fork D L (del U x) V (del A x) B x y p := by
  have m : Minimal D L U V R A B := Tight.minimal o.tight
  have ab := (Minimal.apart m f).symm g
  have uy := (f.front.left g).2
  have fp : Free D (del A x) B p :=
    ⟨(f.u u).2,
      ⟨fun ⟨_,a⟩ => (f.front.left a.1).1 ⟨_,u⟩,fun ⟨_,a⟩ => (f.front.left a.1).2.2 ⟨_,u⟩⟩,
      ⟨fun ⟨_,b⟩ => (f.front.right b).1.2 ⟨_,u⟩,fun ⟨_,b⟩ => Minimal.noBridge m f g b u⟩⟩
  refine ⟨⟨(f.a g).1,(freed g).1,ab.1⟩,⟨(f.a g).2,(freed g).2,ab.2⟩,fp,
    ne g,ne u,fun eq => uy.2 ⟨_,eq.symm ▸ u⟩,(f.outerA g).1,(freed u).1,
    dropIdle _ uy,(freed u).2,(f.back.right g).1,?_⟩
  intro X Y Z l t v c eq
  have base := changeForm (f.shrink (subDel (i := x)) subSelf) keep (drop x) keep
  have less := delCost g
  have smaller := o (changeForm base l t v) (by
    funext s
    have a := congrArg R.act (eq s)
    unfold full run
    rw [peel' g,peel u,(atom (ne g)).slide
      (fun ⟨_,b⟩ => ne u b.2) (fun ⟨_,b⟩ => ne g b.1.symm)]
    exact a) (by have := delCost u; omega)
  omega

theorem Fork.swap (h : Fork D L U V A B x y p) : Fork D L U V A B x p y := by
  refine ⟨h.fx,h.fp,h.fy,h.xp,h.xy,h.yp.symm,h.lx,h.ux,h.up,h.uy,h.vx,?_⟩
  intro X Y Z l t v c eq
  apply h.no l t v c
  intro s
  rw [← eq,(atom h.xp).slide (fun ⟨_,b⟩ => h.xy b.2) (fun ⟨_,b⟩ => h.xp b.1.symm)]

end ForkMove
end Q1Grover.Borrowed.Two
