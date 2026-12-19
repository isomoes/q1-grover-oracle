import Q1Grover.BorrowedWidth

/-! Minimize the relay count over all six matchings with the same full
action. This also rules out moves that change an outer matching. -/
namespace Q1Grover.Borrowed.Width
open Layer

variable {W : Type} {D : W → Prop} {L U V R A B : Layer W} {i j p : W}

noncomputable def full (L U V R A B : Layer W) (s : State W) :=
  R.act (run U A B V (L.act s))

theorem Form.rev (f : Form D L U V R A B) : Form D R V U L B A :=
  ⟨f.r,f.v,f.u,f.l,f.b,f.a,f.ba,f.ab,f.outerB,f.outerA,f.back,f.front⟩

private theorem reverse_eq {X Y Z T P Q : Layer W}
    (h : full L U V R A B = full X Y Z T P Q) :
    full R V U L B A = full T Z Y X Q P := by
  funext s
  have e := congrFun h (full R V U L B A s)
  simpa only [full,run,inv] using congrArg (full T Z Y X Q P) e.symm

section
variable [Fintype W]

def Best (D : W → Prop) (L U V R A B : Layer W) :=
  ∀ {L' U' V' R' A' B' : Layer W}, Form D L' U' V' R' A' B' →
    full L U V R A B = full L' U' V' R' A' B' → A.cost + B.cost ≤ A'.cost + B'.cost

theorem Best.minimal (m : Best D L U V R A B) : Minimal D L U V R A B := by
  intro X Y P Q f eq _
  exact m f (by unfold full; rw [eq])

theorem Best.rev (m : Best D L U V R A B) : Best D R V U L B A := by
  intro X Y Z T P Q f eq
  have := m f.rev (reverse_eq eq)
  omega

end

/- `T` has been taken out of the extra matchings and placed just after L.
The remaining pair A,B is too small to give a valid equivalent form alone. -/
private structure Loose (D : W → Prop) (L U V R A B T : Layer W) : Prop where
  form : Form D L U V R A B
  only : Only D T
  a : A.Apart T
  b : B.Apart T
  swap : ∀ s, T.act (U.act s) = U.act (T.act s)
  exclude : ∀ {X Y Z : Layer W}, Form D X Y Z R A B →
    (∀ s, R.act (run U A B V (T.act (L.act s))) = full X Y Z R A B s) → False

private theorem stillIdle {T : Layer W} (h : L.Apart T) (a : L.Idle i) (b : T.Idle i) :
    (L.join T h).Idle i := by
  constructor
  · rintro ⟨_,g|g⟩
    · exact a.1 ⟨_,g⟩
    · exact b.1 ⟨_,g⟩
  · rintro ⟨_,g|g⟩
    · exact a.2 ⟨_,g⟩
    · exact b.2 ⟨_,g⟩

variable {n : i ≠ j}

private theorem Loose.blocked (d : Loose D L U V R A B (single i j n)) :
    ¬(L.Idle i ∧ L.Idle j) ∧ ¬(V.Idle i ∧ V.Idle j) := by
  have f := d.form
  constructor
  · rintro ⟨x,y⟩
    have z := space n x y
    have g : Form D (L.join _ z) U V R A B :=
      { f with l := f.l.join d.only
               outerA := fun _ _ a => ⟨stillIdle z (f.outerA a).1 (d.a.symm a).1,(f.outerA a).2⟩
               outerB := fun _ _ b => ⟨(f.outerB b).1,stillIdle z (f.outerB b).2 (d.b.symm b).2⟩ }
    exact d.exclude g (by intro s; rw [full,join_act])
  · rintro ⟨x,y⟩
    have z := space n x y
    have t : (single i j n).gate i j := ⟨rfl,rfl⟩
    have back := f.back.add z (d.b t).1.2 (d.b t).2 (d.a t).1 (d.a t).2.1
    have g : Form D L U (V.join _ z) R A B :=
      { f with v := f.v.join d.only, back := back }
    apply d.exclude g
    intro s
    rw [full,run,run,join_act,apartAct z,apartAct d.b,apartAct d.a,d.swap]

private theorem dropSlot (s : Slot U A B) : Slot (del U i) A B := by
  have idle {q} (h : U.Idle q) : (del U i).Idle q :=
    ⟨fun ⟨_,g⟩ => h.1 ⟨_,g.1⟩, fun ⟨_,g⟩ => h.2 ⟨_,g.1⟩⟩
  exact ⟨fun _ _ a => ⟨fun ⟨_,g⟩ => (s.left a).1 ⟨_,g.1⟩,idle (s.left a).2⟩,
    fun _ _ b => ⟨idle (s.right b).1,fun ⟨_,g⟩ => (s.right b).2 ⟨_,g.1⟩⟩⟩

/-- Replace a U gate with the loose gate. The displaced gate is now loose
and can be tested for insertion in either neighbouring layer. -/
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
  intro X Y Z g act
  apply d.exclude g
  intro s
  rw [← act,run,run,join_act,← peel' u,d.swap]

private theorem slot_swap (f : Slot U A B) (g : A.gate i j) (s : State W) :
    (single i j (ne g)).act (U.act s) = U.act ((single i j (ne g)).act s) := by
  apply commute
  · rintro _ _ _ t ⟨rfl,_⟩
    exact (f.left g).1 ⟨_,t⟩
  · rintro _ _ _ ⟨_,rfl⟩ t
    exact (f.left g).2.1 ⟨_,t⟩

variable [Fintype W]
namespace Best
variable (m : Best D L U V R A B) (f : Form D L U V R A B)
include m f

private theorem looseA (a : A.gate i j) :
    Loose D L U V R (del A i) B (single i j (ne a)) := by
  have h := Minimal.apart m.minimal f
  refine ⟨f.shrink subDel subSelf,oneOnly _ (f.a a),space _ (freed a).1 (freed a).2,
    space _ (h.symm a).1 (h.symm a).2,slot_swap f.front a,?_⟩
  intro X Y Z g act
  have le := m g (by
    funext s
    rw [← act,full,run,run,peel' a,slot_swap f.front a])
  have := delCost a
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
  intro X Y Z g act
  have le := m g (by
    funext s
    rw [← act,full,run,run,peel' b,apartAct z,swap])
  have := delCost b
  omega

theorem leftA (a : A.gate i j) : ¬L.Idle j :=
  fun h => (m.looseA f a).blocked.1 ⟨(f.outerA a).1,h⟩

theorem leftB (b : B.gate i j) : ¬L.Idle i :=
  fun h => (m.looseB f b).blocked.1 ⟨h,(f.outerB b).2⟩

theorem partnerA (a : A.gate i j) (u : U.gate i p) : ¬L.Idle p ∧ ¬V.Idle p := by
  have z := space (ne a) (freed u).1 ((dropSlot (i := i) f.front).left a).2
  have ap : (del A i).Idle p :=
    ⟨fun ⟨_,g⟩ => (f.front.left g.1).1 ⟨_,u⟩,
     fun ⟨_,g⟩ => (f.front.left g.1).2.2 ⟨_,u⟩⟩
  have bp : B.Idle p :=
    ⟨fun ⟨_,g⟩ => (f.front.right g).1.2 ⟨_,u⟩,fun ⟨_,g⟩ => Minimal.noBridge m.minimal f a g u⟩
  have h := ((m.looseA f a).replace u z (freed a).1 ap
    ((Minimal.apart m.minimal f).symm a).1 bp).blocked
  exact ⟨fun t => h.1 ⟨(f.outerA a).1,t⟩,fun t => h.2 ⟨(f.back.right a).1,t⟩⟩

theorem partnerB (b : B.gate i j) (u : U.gate p j) : ¬L.Idle p ∧ ¬V.Idle p := by
  have z := space (ne b) ((dropSlot (i := p) f.front).right b).1 (freed u).2
  have ap : A.Idle p :=
    ⟨fun ⟨_,g⟩ => Minimal.noBridge m.minimal f g b u,fun ⟨_,g⟩ => (f.front.left g).2.1 ⟨_,u⟩⟩
  have bp : (del B i).Idle p :=
    ⟨fun ⟨_,g⟩ => (f.front.right g.1).1.1 ⟨_,u⟩,
     fun ⟨_,g⟩ => (f.front.right g.1).2 ⟨_,u⟩⟩
  have h := ((m.looseB f b).replace u z ap (Minimal.apart m.minimal f b).2 bp (freed b).2).blocked
  exact ⟨fun t => h.1 ⟨t,(f.outerB b).2⟩,fun t => h.2 ⟨t,(f.back.left b).2⟩⟩

end Best
end Q1Grover.Borrowed.Width
