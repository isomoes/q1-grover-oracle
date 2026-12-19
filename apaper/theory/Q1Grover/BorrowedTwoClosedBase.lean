import Q1Grover.BorrowedTwoSets
import Q1Grover.BorrowedSix

/-! Restricting a closed set of wires and putting back the four outside matchings. -/
namespace Q1Grover.Borrowed.Two.ClosedPart
open Width Layer GateBound Width.Six Classical

variable {W : Type} {D K : W → Prop} {L U V R A B M X Y Z T : Layer W}

def ClosedOn (K : W → Prop) (M : Layer W) :=
  ∀ ⦃i j⦄, K i → Link M i j → K j

def Outside (D K : W → Prop) (M : Layer W) := Only D M ∧ Only (fun i => ¬K i) M

theorem Outside.idle (e : Outside D K X) {i} (hi : K i) : X.Idle i :=
  ⟨fun ⟨_,g⟩ => (e.2 g).1 hi,fun ⟨_,g⟩ => (e.2 g).2 hi⟩

theorem Outside.apart (e : Outside D K X) (m : Only K M) : M.Apart X :=
  Apart.symm fun _ _ g => ⟨e.idle (m g).1,e.idle (m g).2⟩

theorem Outside.sum (e : Outside D K X) (sub : ∀ i, K i → D i) (m : Only K M) :
    Only D (M.join X (e.apart m)) :=
  Only.join (fun i j g => ⟨sub i (m g).1,sub j (m g).2⟩) e.1

theorem split (k : ClosedOn K M) (m : Only D M) :
    ∃ X : Layer W, ∃ e : Outside D K X,
      M = (M.restrict K).join X (e.apart (restrict_only K M)) := by
  let X := M.restrict fun i => ¬K i
  have e : Outside D K X := ⟨m.filter _,restrict_only _ _⟩
  refine ⟨X,e,?_⟩
  have eq : M.gate = ((M.restrict K).join X (e.apart (restrict_only K M))).gate := by
    funext i j
    apply propext
    constructor
    · intro g
      by_cases h : K i
      · exact .inl ⟨g,h,k h (.inl g)⟩
      exact .inr ⟨g,h,fun t => h (k t (.inr g))⟩
    exact fun g => g.elim (fun t => t.1) (fun t => t.1)
  generalize Layer.join _ _ _ = N at eq ⊢
  cases M
  cases N
  simp_all

private theorem restrictIdle {i} (K : W → Prop) (h : M.Idle i) : (M.restrict K).Idle i :=
  ⟨fun ⟨_,g⟩ => h.1 ⟨_,g.1⟩,fun ⟨_,g⟩ => h.2 ⟨_,g.1⟩⟩

private theorem restrictSlot (K : W → Prop) (s : Slot U A B) : Slot (U.restrict K) A B :=
  ⟨fun _ _ a => ⟨fun ⟨_,g⟩ => (s.left a).1 ⟨_,g.1⟩,restrictIdle K (s.left a).2⟩,
   fun _ _ b => ⟨restrictIdle K (s.right b).1,fun ⟨_,g⟩ => (s.right b).2 ⟨_,g.1⟩⟩⟩

theorem inside (f : Form D L U V R A B) (a : Only K A) (b : Only K B) :
    Form K (L.restrict K) (U.restrict K) (V.restrict K) (R.restrict K) A B :=
  ⟨restrict_only _ _,restrict_only _ _,restrict_only _ _,restrict_only _ _,a,b,f.ab,f.ba,
   fun _ _ g => ⟨restrictIdle K (f.outerA g).1,restrictIdle K (f.outerA g).2⟩,
   fun _ _ g => ⟨restrictIdle K (f.outerB g).1,restrictIdle K (f.outerB g).2⟩,
   restrictSlot K f.front,restrictSlot K f.back⟩

private theorem extendSlot (s : Slot U A B) (u : Only K U) (a : Only K A) (b : Only K B)
    (y : Outside D K Y) : Slot (U.join Y (y.apart u)) A B := by
  constructor
  · intro i j g
    refine ⟨?_,One.joinIdle (s.left g).2 (y.idle (a g).2)⟩
    rintro ⟨_,t|t⟩
    · exact (s.left g).1 ⟨_,t⟩
    exact (y.idle (a g).1).2 ⟨_,t⟩
  intro i j g
  refine ⟨One.joinIdle (s.right g).1 (y.idle (b g).1),?_⟩
  rintro ⟨_,t|t⟩
  · exact (s.right g).2 ⟨_,t⟩
  exact (y.idle (b g).2).1 ⟨_,t⟩

variable (f : Form K L U V R A B) (x : Outside D K X) (y : Outside D K Y)
  (z : Outside D K Z) (t : Outside D K T)

theorem extendForm (sub : ∀ i, K i → D i) :
    Form D (L.join X (x.apart f.l)) (U.join Y (y.apart f.u))
      (V.join Z (z.apart f.v)) (R.join T (t.apart f.r)) A B :=
  ⟨x.sum sub f.l,y.sum sub f.u,z.sum sub f.v,t.sum sub f.r,
   fun i j g => ⟨sub i (f.a g).1,sub j (f.a g).2⟩,
   fun i j g => ⟨sub i (f.b g).1,sub j (f.b g).2⟩,f.ab,f.ba,
   fun _ _ g => ⟨One.joinIdle (f.outerA g).1 (x.idle (f.a g).1),
     One.joinIdle (f.outerA g).2 (t.idle (f.a g).2)⟩,
   fun _ _ g => ⟨One.joinIdle (f.outerB g).1 (t.idle (f.b g).1),
     One.joinIdle (f.outerB g).2 (x.idle (f.b g).2)⟩,
   extendSlot f.front f.u f.a f.b y,extendSlot f.back f.v f.b f.a z⟩

theorem extendAction (s : State W) :
    full (L.join X (x.apart f.l)) (U.join Y (y.apart f.u))
      (V.join Z (z.apart f.v)) (R.join T (t.apart f.r)) A B s =
    run X Y Z T (full L U V R A B s) := by
  unfold full run
  simp only [join_act]
  rw [← apartAct (x.apart f.u),← apartAct (y.apart f.a),← apartAct (x.apart f.a),
    ← apartAct (y.apart f.b),← apartAct (x.apart f.b),
    ← apartAct (y.apart f.v),← apartAct (x.apart f.v),
    ← apartAct (z.apart f.r),← apartAct (y.apart f.r),← apartAct (x.apart f.r)]

end Q1Grover.Borrowed.Two.ClosedPart
