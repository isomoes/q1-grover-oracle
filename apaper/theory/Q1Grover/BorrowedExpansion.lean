import Q1Grover.BorrowedSchedule

/-! Inverse of the four-layer projection. A relay is specified by two
matchings with exactly the same set of intermediate wires. -/

namespace Q1Grover.Borrowed

open Layer

variable {W : Type} {D : W → Prop} {L U V R A B : Layer W}

structure Relay (D : W → Prop) (A : Layer W) where
  put : Layer W
  send : Layer W
  src : ∀ ⦃i a⦄, put.gate i a → D i ∧ ¬D a
  dst : ∀ ⦃a j⦄, send.gate a j → ¬D a ∧ D j
  paired : ∀ a, put.Target a ↔ send.Source a
  path : ∀ i j, A.gate i j ↔ ∃ a, put.gate i a ∧ send.gate a j

namespace Relay

variable (p : Relay D A) (q : Relay D B)

def Fits (L U V R : Layer W) : Prop :=
  (∀ ⦃i a⦄, p.put.gate i a → L.Idle i ∧ V.Idle i ∧ ¬U.Target i) ∧
  (∀ ⦃a j⦄, p.send.gate a j → U.Idle j ∧ R.Idle j ∧ ¬V.Source j)

def Compatible : Prop :=
  (∀ a, p.put.Target a → q.put.Target a → False) ∧
  (∀ i, p.put.Source i → q.send.Target i → False) ∧
  (∀ i, q.put.Source i → p.send.Target i → False)

theorem Compatible.rev {p : Relay D A} {q : Relay D B}
    (c : p.Compatible q) : q.Compatible p :=
  ⟨fun a u v => c.1 a v u, c.2.2, c.2.1⟩

include p in
theorem only : Only D A := by
  intro i j h
  obtain ⟨a,f,g⟩ := (p.path i j).mp h
  exact ⟨(p.src f).1, (p.dst g).2⟩

private theorem stable {i a : W} (f : p.put.gate i a) : ¬p.send.Target i := by
  rintro ⟨b,u⟩
  obtain ⟨j,g⟩ := (p.paired a).mp ⟨_,f⟩
  obtain ⟨k,v⟩ := (p.paired b).mpr ⟨_,u⟩
  exact A.separate ((p.path k i).mpr ⟨b,v,u⟩) ((p.path i j).mpr ⟨a,f,g⟩)

private theorem swap (s : State W) :
    p.send.act (p.put.act s) = A.act (p.put.act (p.send.act s)) := by
  funext j
  by_cases h : p.send.Target j
  · obtain ⟨a,g⟩ := h
    obtain ⟨i,f⟩ := (p.paired a).mpr ⟨j,g⟩
    have e := (p.path i j).mpr ⟨a,f,g⟩
    have nj : ¬p.put.Target j := fun ⟨_,t⟩ => (p.src t).2 (p.dst g).2
    rw [hit e, hit g, keep nj, keep nj, ctrl f, keep (p.stable f), hit g, hit f, Bool.xor_assoc]
  have n : ¬A.Target j := by
    rintro ⟨i,e⟩
    obtain ⟨_,_,g⟩ := (p.path i j).mp e
    exact h ⟨_,g⟩
  rw [keep n, keep h]
  by_cases t : p.put.Target j
  · obtain ⟨i,f⟩ := t
    rw [hit f, hit f, keep h, keep (p.stable f)]
  rw [keep t, keep t, keep h]

theorem forward (s : State W) :
    p.send.act (p.put.act (p.send.act (p.put.act s))) = A.act s := by
  rw [p.swap (p.send.act _), inv, inv]

theorem backward (s : State W) :
    p.put.act (p.send.act (p.put.act (p.send.act s))) = A.act s := by
  simpa using (congrArg p.put.act (congrArg p.send.act
    (congrArg p.put.act (congrArg p.send.act (p.forward (A.act s)))))).symm

theorem apart (c : p.Compatible q) : p.put.Apart q.send := by
  intro a j g
  exact ⟨⟨fun ⟨_,f⟩ => (q.dst g).1 (p.src f).1,
          fun t => c.1 a t ((q.paired a).mpr ⟨_,g⟩)⟩,
         ⟨fun t => c.2.1 j t ⟨_,g⟩, fun ⟨_,f⟩ => (p.src f).2 (q.dst g).2⟩⟩

def mixed (c : p.Compatible q) := p.put.join q.send (p.apart q c)

private theorem exchange {X Y : Layer W} (h : X.Apart Y) (s : State W) :
    Y.act (X.act s) = X.act (Y.act s) :=
  commute (fun _ _ _ f g => (h g).1.2 ⟨_,f⟩)
    (fun _ _ _ g f => (h g).2.1 ⟨_,f⟩) s

private theorem middle (c : p.Compatible q) (s : State W) :
    let X := p.mixed q c
    let Y := q.mixed p c.rev
    Y.act (X.act (Y.act (X.act s))) = B.act (A.act s) := by
  have puts (t : State W) : q.put.act (p.put.act t) = p.put.act (q.put.act t) :=
    commute (fun _ _ _ f g => (p.src f).2 (q.src g).1)
      (fun _ _ _ g f => (q.src g).2 (p.src f).1) t
  have sends (t : State W) : q.send.act (p.send.act t) = p.send.act (q.send.act t) :=
    commute (fun _ _ _ f g => (q.dst g).1 (p.dst f).2)
      (fun _ _ _ g f => (p.dst f).1 (q.dst g).2) t
  have st := exchange (q.apart p c.rev)
  have ps := exchange (p.apart q c)
  dsimp only [mixed]
  simp only [join_act]
  -- Move the first A send, then the second A write and send, to the left in time.
  rw [st (q.send.act (p.put.act s)), ← sends (p.put.act s),
      ← puts (q.send.act (p.send.act _)), ← ps (p.send.act _),
      st, ← sends, st, ← sends, p.forward, q.backward]

private theorem outsideIdle {M : Layer W} (h : Only D M) {a : W}
    (ha : ¬D a) : M.Idle a :=
  ⟨fun ⟨_,g⟩ => ha (h g).1, fun ⟨_,g⟩ => ha (h g).2⟩

theorem free (c : p.Compatible q) (f : p.Fits L U V R) (g : q.Fits R V U L)
    (l : Only D L) (v : Only D V) :
    L.Apart (p.mixed q c) ∧ V.Apart (p.mixed q c) := by
  constructor
  · rintro i j (e|e)
    · exact ⟨(f.1 e).1, outsideIdle l (p.src e).2⟩
    · exact ⟨outsideIdle l (q.dst e).1, (g.2 e).2.1⟩
  · rintro i j (e|e)
    · exact ⟨(f.1 e).2.1, outsideIdle v (p.src e).2⟩
    · exact ⟨outsideIdle v (q.dst e).1, (g.2 e).1⟩

private theorem slide (c : p.Compatible q) (f : p.Fits L U V R) (g : q.Fits R V U L)
    (u : Only D U) (s : State W) :
    U.act ((p.mixed q c).act s) = (p.mixed q c).act (U.act s) := by
  apply commute
  · rintro i j k (e|e) t
    · exact (p.src e).2 (u t).1
    · exact (g.2 e).2.2 ⟨_,t⟩
  · rintro i j k t (e|e)
    · exact (f.1 e).2.2 ⟨_,t⟩
    · exact (q.dst e).1 (u t).2

end Relay

/-- Table in §3. `a` and `b` include the assignment of distinct borrowed
wires to the direct gates. The second row uses the reversed layer order. -/
structure Expansion (D : W → Prop) (L U V R A B : Layer W) where
  l : Only D L
  u : Only D U
  v : Only D V
  r : Only D R
  a : Relay D A
  b : Relay D B
  fa : a.Fits L U V R
  fb : b.Fits R V U L
  c : a.Compatible b

namespace Expansion

variable (e : Expansion D L U V R A B)

def first := L.join (e.a.mixed e.b e.c) (e.a.free e.b e.c e.fa e.fb e.l e.v).1
def second := U.join (e.b.mixed e.a e.c.rev) (e.b.free e.a e.c.rev e.fb e.fa e.r e.u).2
def third := V.join (e.a.mixed e.b e.c) (e.a.free e.b e.c e.fa e.fb e.l e.v).2
def fourth := R.join (e.b.mixed e.a e.c.rev) (e.b.free e.a e.c.rev e.fb e.fa e.r e.u).1

theorem correct (s : State W) :
    run e.first e.second e.third e.fourth s =
      R.act (V.act (B.act (A.act (U.act (L.act s))))) := by
  have h := e.b.free e.a e.c.rev e.fb e.fa e.r e.u
  have k := e.a.free e.b e.c e.fa e.fb e.l e.v
  simp only [run, first, second, third, fourth, join_act]
  rw [e.a.slide e.b e.c e.fa e.fb e.u, Relay.exchange h.1,
      Relay.exchange k.2, ← e.b.slide e.a e.c.rev e.fb e.fa e.v, e.a.middle e.b e.c]

theorem restores : Restores D (run e.first e.second e.third e.fourth) := by
  intro s j hj
  rw [e.correct, e.r.outside hj, e.v.outside hj, e.b.only.outside hj,
    e.a.only.outside hj, e.u.outside hj, e.l.outside hj]

theorem independent : Independent D (run e.first e.second e.third e.fourth) := by
  intro s t h
  rw [e.correct, e.correct]
  exact e.r.agree (e.v.agree (e.b.only.agree (e.a.only.agree (e.u.agree (e.l.agree h)))))

/-- Keep exactly the two legs of each data-to-data path via a non-data wire. -/
def extracted (h : Shape D L U V R) : Relay D (extra h) where
  put := L.filter fun i a => D i ∧ ¬D a ∧ ∃ j, D j ∧ U.gate a j
  send := U.filter fun a j => ¬D a ∧ D j ∧ ∃ i, D i ∧ L.gate i a
  src := fun _ _ f => ⟨f.2.1,f.2.2.1⟩
  dst := fun _ _ g => ⟨g.2.1,g.2.2.1⟩
  paired := by
    intro a
    constructor
    · rintro ⟨i,f,di,na,j,dj,g⟩
      exact ⟨j,g,na,dj,i,di,f⟩
    · rintro ⟨j,g,na,dj,i,di,f⟩
      exact ⟨i,f,di,na,j,dj,g⟩
  path := by
    intro i j
    constructor
    · rintro ⟨di,dj,a,na,f,g⟩
      exact ⟨a,⟨f,di,na,j,dj,g⟩,g,na,dj,i,di,f⟩
    · rintro ⟨a,f,g⟩
      exact ⟨f.2.1,g.2.2.1,a,f.2.2.1,f.1,g.1⟩

private theorem fits (h : Shape D L U V R) :
    (extracted h).Fits (L.restrict D) (U.restrict D) (V.restrict D) (R.restrict D) := by
  constructor
  · rintro i a ⟨f,_,na,j,_,g⟩
    obtain ⟨v,_,n,_⟩ := h na f g
    exact ⟨restrict_idle_src f na, restrict_idle_src v na, fun ⟨_,t⟩ => n ⟨_,t.1⟩⟩
  · rintro a j ⟨g,na,_,i,_,f⟩
    obtain ⟨_,r,_,n⟩ := h na f g
    exact ⟨restrict_idle_dst g na, restrict_idle_dst r na, fun ⟨_,t⟩ => n ⟨_,t.1⟩⟩

def projected (h : Shape D L U V R) (k : Shape D R V U L) :
    Expansion D (L.restrict D) (U.restrict D) (V.restrict D) (R.restrict D)
      (extra h) (extra k) where
  l := restrict_only D L
  u := restrict_only D U
  v := restrict_only D V
  r := restrict_only D R
  a := extracted h
  b := extracted k
  fa := fits h
  fb := fits k
  c := by
    refine ⟨?_,?_,?_⟩
    · rintro a ⟨i,f,_,na,j,_,g⟩ ⟨_,t⟩
      exact R.separate t.1 (h na f g).2.1
    · rintro i ⟨a,f,_,na,j,_,g⟩ ⟨_,t⟩
      exact V.separate t.1 (h na f g).1
    · rintro i ⟨a,f,_,na,j,_,g⟩ ⟨_,t⟩
      exact U.separate t.1 (k na f g).1

theorem reexpand (h : Shape D L U V R) (k : Shape D R V U L)
    (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    let p := projected h k
    run p.first p.second p.third p.fourth = run L U V R := by
  funext s
  exact ((projected h k).correct s).trans (project h k f g s).symm

/-- Activity is measured in the two orientations after middle cancellation. -/
def active (D : W → Prop) (L U V R : Layer W) (a : W) :=
  ¬D a ∧ ∃ i j, D i ∧ D j ∧
    ((L.gate i a ∧ U.gate a j) ∨ (R.gate i a ∧ V.gate a j))

private theorem support (h : Shape D L U V R) (k : Shape D R V U L)
    (c : (extracted h).Compatible (extracted k)) :
    Only (fun a => D a ∨ active D L U V R a) ((extracted h).mixed (extracted k) c) := by
  rintro i j (⟨f,di,nj,t,dt,g⟩|⟨g,ni,dj,t,dt,f⟩)
  · exact ⟨.inl di, .inr ⟨nj,i,t,di,dt,.inl ⟨f,g⟩⟩⟩
  · exact ⟨.inr ⟨ni,t,j,dt,dj,.inr ⟨f,g⟩⟩, .inl dj⟩

theorem active_only (h : Shape D L U V R) (k : Shape D R V U L) :
    let p := projected h k
    let S := fun a => D a ∨ active D L U V R a
    Only S p.first ∧ Only S p.second ∧ Only S p.third ∧ Only S p.fourth := by
  let p := projected h k
  let S := fun a => D a ∨ active D L U V R a
  have base (M : Layer W) : Only S (M.restrict D) :=
    fun _ _ g => ⟨.inl g.2.1,.inl g.2.2⟩
  have x := support h k p.c
  have y : Only S (p.b.mixed p.a p.c.rev) := by
    have flip (a : W) : D a ∨ active D R V U L a → S a := by
      rintro (d|⟨n,i,j,di,dj,t⟩)
      · exact .inl d
      · exact .inr ⟨n,i,j,di,dj,t.symm⟩
    intro i j g
    have z := support k h p.c.rev g
    exact ⟨flip i z.1,flip j z.2⟩
  exact ⟨(base L).join x, (base U).join y, (base V).join x, (base R).join y⟩

def Sub (X Y : Layer W) := ∀ ⦃i j⦄, X.gate i j → Y.gate i j

private theorem subset (h : Shape D L U V R) (k : Shape D R V U L) :
    let p := projected h k
    Sub p.first L ∧ Sub p.second U ∧ Sub p.third V ∧ Sub p.fourth R := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j (t|t|⟨g,n,_,a,_,f⟩)
    · exact t.1
    · exact t.1
    · exact (k n f g).2.1
  · rintro i j (t|⟨f,_,n,a,_,g⟩|t)
    · exact t.1
    · exact (k n f g).1
    · exact t.1
  · rintro i j (t|⟨f,_,n,a,_,g⟩|t)
    · exact t.1
    · exact (h n f g).1
    · exact t.1
  · rintro i j (t|t|⟨g,n,_,a,_,f⟩)
    · exact t.1
    · exact t.1
    · exact (h n f g).2.1

/-- No shape or reduction hypothesis on the original implementation.
The expanded gates form a subset of each original matching, and touch
only data and active relays. -/
theorem normalize (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    let X := U.diff V
    let Y := V.diff U
    let S := fun a => D a ∨ active D L X Y R a
    ∃ A B, ∃ p : Expansion D (L.restrict D) (X.restrict D) (Y.restrict D) (R.restrict D) A B,
      run p.first p.second p.third p.fourth = run L U V R ∧
      (Sub p.first L ∧ Sub p.second U ∧ Sub p.third V ∧ Sub p.fourth R) ∧
      (Only S p.first ∧ Only S p.second ∧ Only S p.third ∧ Only S p.fourth) := by
  rw [← trim L U V R] at f g ⊢
  have t := protect f g
  have h := t.shape (diff_reduced U V)
  have k := t.rev.shape (diff_reduced V U)
  obtain ⟨l,u,v,r⟩ := subset h k
  exact ⟨_,_,projected h k,reexpand h k f g,
    ⟨l,fun _ _ e => (u e).1,fun _ _ e => (v e).1,r⟩,active_only h k⟩

end Expansion

end Q1Grover.Borrowed
