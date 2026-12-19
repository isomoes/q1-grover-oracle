import Q1Grover.BorrowedWidthBase

/-! Local rewrites at fixed direct gate count, including shared endpoints
and the middle edge that would otherwise charge two relays at once. -/
namespace Q1Grover.Borrowed.Width
open Layer
noncomputable section

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W} {i j k q : W}

def Minimal (D : W → Prop) (L U V R A B : Layer W) :=
  ∀ {X Y P Q : Layer W}, Form D L X Y R P Q →
    run U A B V = run X P Q Y →
    U.cost + V.cost + A.cost + B.cost = X.cost + Y.cost + P.cost + Q.cost →
    A.cost + B.cost ≤ P.cost + Q.cost

namespace Minimal
variable (m : Minimal D L U V R A B) (f : Form D L U V R A B)
include m f

/-- For a shared source, send A to U and B to V, even for equal gates. -/
theorem noSrc (a : A.gate i j) (b : B.gate i k) : False := by
  have x := space (ne a) (f.front.right b).1 (f.front.left a).2
  have y := space (ne b) (f.back.right a).1 (f.back.left b).2
  have d := f.shrink (subDel (i := i)) (subDel (i := i))
  have s := d.front.add x (freed a).1.2 (freed a).2 (freed b).1
    (fun ⟨_,t⟩ => f.ab a t.1)
  have t := d.back.add y (freed b).1.2 (freed b).2 (freed a).1
    (fun ⟨_,g⟩ => f.ba b g.1)
  have e : Form D L (U.join _ x) (V.join _ y) R (del A i) (del B i) :=
    { d with u := f.u.join (oneOnly _ (f.a a)), v := f.v.join (oneOnly _ (f.b b)),
             front := s, back := t }
  have h := m e (by
    funext w
    rw [run,run,join_act,join_act,apartAct y,peel' a,peel b])
    (by rw [addCost,addCost,delCost a,delCost b]; omega)
  have := delCost a
  have := delCost b
  omega

/-- The other shared role reverses the two destinations. -/
theorem noDst (a : A.gate i j) (b : B.gate k j) : False := by
  have x := space (ne b) (f.front.right b).1 (f.front.left a).2
  have y := space (ne a) (f.back.right a).1 (f.back.left b).2
  have d := f.shrink (subDel (i := i)) (subDel (i := k))
  have s := d.front.add x (fun ⟨_,g⟩ => f.ab g.1 b) (freed a).2
    (freed b).1 (freed b).2.1
  have t := d.back.add y (fun ⟨_,g⟩ => f.ba g.1 a) (freed b).2
    (freed a).1 (freed a).2.1
  have e : Form D L (U.join _ x) (V.join _ y) R (del A i) (del B k) :=
    { d with u := f.u.join (oneOnly _ (f.b b)), v := f.v.join (oneOnly _ (f.a a)),
             front := s, back := t }
  have h := m e (by
    funext w
    rw [run,run,join_act,join_act,apartAct y,commute f.ab f.ba,peel' b,peel a,
      commute d.ba d.ab])
    (by rw [addCost,addCost,delCost a,delCost b]; omega)
  have := delCost a
  have := delCost b
  omega

theorem occupiedA (a : A.gate i j) : U.Source i := by
  by_contra n
  have x := space (ne a) ⟨n,(f.front.left a).1⟩ (f.front.left a).2
  have d := f.shrink (subDel (i := i)) subSelf
  have s := d.front.add x (freed a).1.2 (freed a).2
    ⟨fun ⟨_,t⟩ => m.noSrc f a t, fun ⟨_,t⟩ => f.ba t a⟩
    (fun ⟨_,t⟩ => f.ab a t)
  have e : Form D L (U.join _ x) V R (del A i) B :=
    { d with u := f.u.join (oneOnly _ (f.a a)), front := s }
  have h := m e (by funext w; rw [run,run,join_act,peel' a])
    (by rw [addCost,delCost a]; omega)
  have := delCost a
  omega

theorem occupiedB (b : B.gate k q) : U.Target q := by
  by_contra n
  have x := space (ne b) (f.front.right b).1 ⟨(f.front.right b).2,n⟩
  have d := f.shrink subSelf (subDel (i := k))
  have s := d.front.add x (fun ⟨_,t⟩ => f.ab t b)
    ⟨fun ⟨_,t⟩ => f.ba b t, fun ⟨_,t⟩ => m.noDst f t b⟩
    (freed b).1 (freed b).2.1
  have e : Form D L (U.join _ x) V R A (del B k) :=
    { d with u := f.u.join (oneOnly _ (f.b b)), front := s }
  have h := m e (by
    funext w
    rw [run,run,join_act,commute f.ab f.ba,peel' b,commute d.ba d.ab])
    (by rw [addCost,delCost b]; omega)
  have := delCost b
  omega

omit m f [Fintype W] in
private theorem lessSlot (s : Slot U A B) : Slot (del U i) A B := by
  have src {x} : (del U i).Source x → U.Source x := fun ⟨_,t⟩ => ⟨_,t.1⟩
  have dst {x} : (del U i).Target x → U.Target x := fun ⟨_,t⟩ => ⟨_,t.1⟩
  have idle {x} (h : U.Idle x) : (del U i).Idle x :=
    ⟨fun g => h.1 (src g),fun g => h.2 (dst g)⟩
  exact ⟨fun _ _ a => ⟨fun g => (s.left a).1 (dst g),idle (s.left a).2⟩,
    fun _ _ b => ⟨idle (s.right b).1,fun g => (s.right b).2 (src g)⟩⟩

omit m f [Fintype W] in
private theorem through {n : i ≠ q} (a : ¬A.Source q) (b : ¬A.Target i) (s : State W) :
    A.act ((single i q n).act s) = (single i q n).act (A.act s) := by
  apply commute
  · rintro _ _ _ ⟨_,rfl⟩ g
    exact a ⟨_,g⟩
  · rintro _ _ _ g ⟨rfl,_⟩
    exact b ⟨_,g⟩

omit m f [Fintype W] in
private theorem afterAdd {n : i ≠ j} (x : U.Apart (single i j n))
    (h : U.Idle q) (a : q ≠ i) (b : q ≠ j) : (U.join _ x).Idle q := by
  constructor
  · rintro ⟨_,g|g⟩
    · exact h.1 ⟨_,g⟩
    · exact a g.1
  · rintro ⟨_,g|g⟩
    · exact h.2 ⟨_,g⟩
    · exact b g.2

/-- Simultaneously replace the crossing gate by both direct gates in U
and insert the old crossing gate into V. -/
theorem noBridge (a : A.gate i j) (b : B.gate k q) (u : U.gate i q) : False := by
  have x := space (ne u) (f.back.right a).1 (f.back.left b).2
  have ai := not_target a
  have aq : ¬A.Source q := fun ⟨_,t⟩ => f.ba b t
  have bi : ¬B.Target i := fun ⟨_,t⟩ => f.ba t a
  have bq := not_source b
  have d := f.shrink (subDel (i := i)) (subDel (i := k))
  have t := d.back.add x (fun ⟨_,g⟩ => bi ⟨_,g.1⟩) (freed b).2
    (freed a).1 (fun ⟨_,g⟩ => aq ⟨_,g.1⟩)
  have s := lessSlot (i := i) f.front
  have y := space (ne a) (freed u).1 (s.left a).2
  have ki : k ≠ i := by rintro rfl; exact m.noSrc f a b
  have kj : k ≠ j := by rintro rfl; exact f.ab a b
  have qj : q ≠ j := by rintro rfl; exact m.noDst f a b
  have z := space (ne b) (afterAdd y (s.right b).1 ki kj)
    (afterAdd y (freed u).2 (ne u).symm qj)
  have s₁ := (lessSlot d.front).add y (freed a).1.2 (freed a).2
    ⟨fun ⟨_,g⟩ => m.noSrc f a g.1,fun ⟨_,g⟩ => bi ⟨_,g.1⟩⟩
    (fun ⟨_,g⟩ => f.ab a g.1)
  have s₂ := s₁.add z (fun ⟨_,g⟩ => f.ab g.1 b)
    ⟨fun ⟨_,g⟩ => aq ⟨_,g.1⟩,fun ⟨_,g⟩ => m.noDst f g.1 b⟩
    (freed b).1 (freed b).2.1
  have ud : Only D (del U i) := f.u.filter _
  have e : Form D L (((del U i).join _ y).join _ z) (V.join _ x) R (del A i) (del B k) :=
    { d with u := (ud.join (oneOnly _ (f.a a))).join (oneOnly _ (f.b b)),
             v := f.v.join (oneOnly _ (f.u u)), front := s₂, back := t }
  have h := m e (by
    funext w
    rw [run,run,join_act,apartAct x,join_act,join_act,peel u,through aq ai,through bq bi,
      peel' a,peel' b,through (A := del A i) (fun ⟨_,g⟩ => aq ⟨_,g.1⟩)
        (fun ⟨_,g⟩ => f.ab g.1 b)])
    (by rw [addCost,addCost,addCost,delCost u,delCost a,delCost b]; omega)
  have := delCost a
  have := delCost b
  omega

end Minimal
end
end Q1Grover.Borrowed.Width
