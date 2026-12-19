import Q1Grover.BorrowedResidueMoves

/-! Cost-preserving variants of the front moves in `BorrowedResidueMoves`.
Minimize relays at fixed unexpanded cost, allowing the outer layers to change. -/
namespace Q1Grover.Borrowed.GateBound
open Width Layer

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W} {i j p : W}

def Tight (D : W → Prop) (L U V R A B : Layer W) :=
  ∀ {X Y Z T P Q : Layer W}, Form D X Y Z T P Q →
    full L U V R A B = full X Y Z T P Q →
    L.cost + U.cost + V.cost + R.cost + A.cost + B.cost =
      X.cost + Y.cost + Z.cost + T.cost + P.cost + Q.cost →
    A.cost + B.cost ≤ P.cost + Q.cost

theorem Tight.minimal (m : Tight D L U V R A B) : Minimal D L U V R A B := by
  intro X Y P Q f eq c
  exact m f (by unfold full; rw [eq]) (by omega)

theorem Tight.rev (m : Tight D L U V R A B) : Tight D R V U L B A := by
  intro X Y Z T P Q f eq c
  have h := m f.rev (by
    funext s
    have e := congrFun eq (full L U V R A B s)
    simpa only [full,run,inv] using congrArg (full T Z Y X Q P) e.symm) (by omega)
  omega

/-- A detached gate cannot be reinserted into the first two layers
at an additional cost of exactly one. -/
private structure Loose (D : W → Prop) (L U V R A B T : Layer W) : Prop where
  form : Form D L U V R A B
  only : Only D T
  a : A.Apart T
  b : B.Apart T
  swap : ∀ s, T.act (U.act s) = U.act (T.act s)
  exclude : ∀ {X Y : Layer W}, Form D X Y V R A B →
    X.cost + Y.cost = L.cost + U.cost + 1 →
    (∀ s, R.act (run U A B V (T.act (L.act s))) = full X Y V R A B s) → False

omit [Fintype W] in
private theorem idleJoin {T : Layer W} (h : L.Apart T) (a : L.Idle i) (b : T.Idle i) :
    (L.join T h).Idle i := by
  constructor
  · rintro ⟨_,g|g⟩
    · exact a.1 ⟨_,g⟩
    · exact b.1 ⟨_,g⟩
  · rintro ⟨_,g|g⟩
    · exact a.2 ⟨_,g⟩
    · exact b.2 ⟨_,g⟩

variable {n : i ≠ j}

private theorem Loose.blocked (d : Loose D L U V R A B (single i j n))
    (x : L.Idle i) (y : L.Idle j) : False := by
  have f := d.form
  have z := space n x y
  have g : Form D (L.join _ z) U V R A B :=
    { f with l := f.l.join d.only
             outerA := fun _ _ a => ⟨idleJoin z (f.outerA a).1 (d.a.symm a).1,(f.outerA a).2⟩
             outerB := fun _ _ b => ⟨(f.outerB b).1,idleJoin z (f.outerB b).2 (d.b.symm b).2⟩ }
  exact d.exclude g (by rw [addCost]; omega) (by intro s; rw [full,join_act])

omit [Fintype W] in
private theorem dropSlot (s : Slot U A B) : Slot (del U i) A B := by
  have idle {q} (h : U.Idle q) : (del U i).Idle q :=
    ⟨fun ⟨_,g⟩ => h.1 ⟨_,g.1⟩, fun ⟨_,g⟩ => h.2 ⟨_,g.1⟩⟩
  exact ⟨fun _ _ a => ⟨fun ⟨_,g⟩ => (s.left a).1 ⟨_,g.1⟩,idle (s.left a).2⟩,
    fun _ _ b => ⟨idle (s.right b).1,fun ⟨_,g⟩ => (s.right b).2 ⟨_,g.1⟩⟩⟩

private theorem Loose.replace {x y : W} (d : Loose D L U V R A B (single i j n))
    (u : U.gate x y) (z : (del U x).Apart (single i j n))
    (ax : A.Idle x) (ay : A.Idle y) (bx : B.Idle x) (by' : B.Idle y) :
    Loose D L ((del U x).join _ z) V R A B (single x y (ne u)) := by
  have t : (single i j n).gate i j := ⟨rfl,rfl⟩
  have f := d.form
  have ud : Only D (del U x) := f.u.filter _
  have front := (dropSlot f.front).add z (d.a t).1.2 (d.a t).2 (d.b t).1 (d.b t).2.1
  refine ⟨{ f with u := ud.join d.only, front := front },oneOnly _ (f.u u),
    space _ ax ay,space _ bx by',?_,?_⟩
  · intro s
    rw [join_act,join_act,← peel' u,d.swap,peel u,apartAct z]
  intro X Y g cost act
  apply d.exclude g (by rw [addCost,← delCost u] at cost; exact cost)
  intro s
  rw [← act,run,run,join_act,← peel' u,d.swap]

private theorem Loose.insertV (d : Loose D L U V R A B (single i j n))
    (z : V.Apart (single i j n)) :
    Form D L U (V.join _ z) R A B ∧
    ∀ s, run U A B (V.join _ z) s = run U A B V ((single i j n).act s) := by
  have t : (single i j n).gate i j := ⟨rfl,rfl⟩
  have back := d.form.back.add z (d.b t).1.2 (d.b t).2 (d.a t).1 (d.a t).2.1
  refine ⟨{ d.form with v := d.form.v.join d.only, back := back }, fun s => ?_⟩
  rw [run,run,join_act,apartAct z,apartAct d.b,apartAct d.a,d.swap]

namespace Tight
variable (m : Tight D L U V R A B) (f : Form D L U V R A B)
include m f

private theorem looseA (a : A.gate i j) :
    Loose D L U V R (del A i) B (single i j (ne a)) := by
  have h := Minimal.apart m.minimal f
  have swap (s : State W) :
      (single i j (ne a)).act (U.act s) = U.act ((single i j (ne a)).act s) := by
    apply commute
    · rintro _ _ _ t ⟨rfl,_⟩
      exact (f.front.left a).1 ⟨_,t⟩
    · rintro _ _ _ ⟨_,rfl⟩ t
      exact (f.front.left a).2.1 ⟨_,t⟩
  refine ⟨f.shrink subDel subSelf,oneOnly _ (f.a a),space _ (freed a).1 (freed a).2,
    space _ (h.symm a).1 (h.symm a).2,swap,?_⟩
  intro X Y g cost act
  have := delCost a
  have le := m g (by
    funext s
    rw [← act,full,run,run,peel' a,swap]) (by omega)
  omega

private theorem looseB (b : B.gate i j) :
    Loose D L U V R A (del B i) (single i j (ne b)) := by
  have h := Minimal.apart m.minimal f
  have z := space (ne b) (h b).1 (h b).2
  have swap (s : State W) :
      (single i j (ne b)).act (U.act s) = U.act ((single i j (ne b)).act s) := by
    apply commute
    · rintro _ _ _ t ⟨rfl,_⟩
      exact (f.front.right b).1.2 ⟨_,t⟩
    · rintro _ _ _ ⟨_,rfl⟩ t
      exact (f.front.right b).2 ⟨_,t⟩
  refine ⟨f.shrink subSelf subDel,oneOnly _ (f.b b),z,
    space _ (freed b).1 (freed b).2,swap,?_⟩
  intro X Y g cost act
  have := delCost b
  have le := m g (by
    funext s
    rw [← act,full,run,run,peel' b,apartAct z,swap]) (by omega)
  omega

theorem leftA (a : A.gate i j) : ¬L.Idle j :=
  (m.looseA f a).blocked (f.outerA a).1

theorem leftB (b : B.gate i j) : ¬L.Idle i :=
  fun h => (m.looseB f b).blocked h (f.outerB b).2

theorem partnerA (a : A.gate i j) (u : U.gate i p) : ¬L.Idle p := by
  have z := space (ne a) (freed u).1 ((dropSlot (i := i) f.front).left a).2
  have ap : (del A i).Idle p :=
    ⟨fun ⟨_,g⟩ => (f.front.left g.1).1 ⟨_,u⟩,
     fun ⟨_,g⟩ => (f.front.left g.1).2.2 ⟨_,u⟩⟩
  have bp : B.Idle p :=
    ⟨fun ⟨_,g⟩ => (f.front.right g).1.2 ⟨_,u⟩,fun ⟨_,g⟩ => Minimal.noBridge m.minimal f a g u⟩
  exact ((m.looseA f a).replace u z (freed a).1 ap
    ((Minimal.apart m.minimal f).symm a).1 bp).blocked (f.outerA a).1

theorem partnerB (b : B.gate i j) (u : U.gate p j) : ¬L.Idle p := by
  have z := space (ne b) ((dropSlot (i := p) f.front).right b).1 (freed u).2
  have ap : A.Idle p :=
    ⟨fun ⟨_,g⟩ => Minimal.noBridge m.minimal f g b u,fun ⟨_,g⟩ => (f.front.left g).2.1 ⟨_,u⟩⟩
  have bp : (del B i).Idle p :=
    ⟨fun ⟨_,g⟩ => (f.front.right g.1).1.1 ⟨_,u⟩,
     fun ⟨_,g⟩ => (f.front.right g.1).2 ⟨_,u⟩⟩
  intro hp
  exact ((m.looseB f b).replace u z ap (Minimal.apart m.minimal f b).2 bp (freed b).2).blocked
    hp (f.outerB b).2

/-- A displaced front gate cannot fit in V either: this would remove a
relay at unchanged unexpanded cost, with both outer layers fixed. -/
theorem partnerAV (a : A.gate i j) (u : U.gate i p) : ¬V.Idle p := by
  intro hp
  have z := space (ne a) (freed u).1 ((dropSlot (i := i) f.front).left a).2
  have ap : (del A i).Idle p :=
    ⟨fun ⟨_,g⟩ => (f.front.left g.1).1 ⟨_,u⟩,
     fun ⟨_,g⟩ => (f.front.left g.1).2.2 ⟨_,u⟩⟩
  have bp : B.Idle p :=
    ⟨fun ⟨_,g⟩ => (f.front.right g).1.2 ⟨_,u⟩,fun ⟨_,g⟩ => Minimal.noBridge m.minimal f a g u⟩
  have d := m.looseA f a
  have e := d.replace u z (freed a).1 ap ((Minimal.apart m.minimal f).symm a).1 bp
  obtain ⟨g,eq⟩ := e.insertV (space (ne u) (f.back.right a).1 hp)
  have le := m.minimal g (by
    funext s
    rw [eq,run,run,join_act,← peel' u,peel' a])
    (by rw [addCost,addCost,delCost a,delCost u]; omega)
  have := delCost a
  omega

theorem partnerBV (b : B.gate i j) (u : U.gate p j) : ¬V.Idle p := by
  intro hp
  have z := space (ne b) ((dropSlot (i := p) f.front).right b).1 (freed u).2
  have ap : A.Idle p :=
    ⟨fun ⟨_,g⟩ => Minimal.noBridge m.minimal f g b u,fun ⟨_,g⟩ => (f.front.left g).2.1 ⟨_,u⟩⟩
  have bp : (del B i).Idle p :=
    ⟨fun ⟨_,g⟩ => (f.front.right g.1).1.1 ⟨_,u⟩,
     fun ⟨_,g⟩ => (f.front.right g.1).2 ⟨_,u⟩⟩
  have d := m.looseB f b
  have e := d.replace u z ap (Minimal.apart m.minimal f b).2 bp (freed b).2
  obtain ⟨g,eq⟩ := e.insertV (space (ne u) hp (f.back.left b).2)
  have le := m.minimal g (by
    funext s
    rw [eq,run,run,join_act,← peel' u,peel' b,apartAct d.a])
    (by rw [addCost,addCost,delCost b,delCost u]; omega)
  have := delCost b
  omega

end Tight
end Q1Grover.Borrowed.GateBound
