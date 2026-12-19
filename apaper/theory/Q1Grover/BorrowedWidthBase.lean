import Q1Grover.BorrowedExpansion
import Q1Grover.BorrowedCost

/-! Six data matchings, with the middle constraints grouped by time slot. -/
namespace Q1Grover.Borrowed.Width

open Layer Classical
noncomputable section

variable {W : Type} {D : W → Prop} {L U V R A B X Y : Layer W} {i j k : W}

def Cross (A B : Layer W) := ∀ ⦃i j k⦄, A.gate i j → B.gate j k → False

structure Slot (U A B : Layer W) : Prop where
  left : ∀ ⦃i j⦄, A.gate i j → ¬U.Target i ∧ U.Idle j
  right : ∀ ⦃i j⦄, B.gate i j → U.Idle i ∧ ¬U.Source j

structure Form (D : W → Prop) (L U V R A B : Layer W) : Prop where
  l : Only D L
  u : Only D U
  v : Only D V
  r : Only D R
  a : Only D A
  b : Only D B
  ab : Cross A B
  ba : Cross B A
  outerA : ∀ ⦃i j⦄, A.gate i j → L.Idle i ∧ R.Idle j
  outerB : ∀ ⦃i j⦄, B.gate i j → R.Idle i ∧ L.Idle j
  front : Slot U A B
  back : Slot V B A

theorem ofExpansion (e : Expansion D L U V R A B) : Form D L U V R A B := by
  have ha {i j} (g : A.gate i j) := (e.a.path i j).mp g
  have hb {i j} (g : B.gate i j) := (e.b.path i j).mp g
  refine ⟨e.l,e.u,e.v,e.r,e.a.only,e.b.only,?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i j k f g
    obtain ⟨_,_,s⟩ := ha f
    obtain ⟨_,t,_⟩ := hb g
    exact e.c.2.2 j ⟨_,t⟩ ⟨_,s⟩
  · intro i j k f g
    obtain ⟨_,_,s⟩ := hb f
    obtain ⟨_,t,_⟩ := ha g
    exact e.c.2.1 j ⟨_,t⟩ ⟨_,s⟩
  · intro i j f
    obtain ⟨_,s,t⟩ := ha f
    exact ⟨(e.fa.1 s).1,(e.fa.2 t).2.1⟩
  · intro i j f
    obtain ⟨_,s,t⟩ := hb f
    exact ⟨(e.fb.1 s).1,(e.fb.2 t).2.1⟩
  · intro i j f
    obtain ⟨_,s,t⟩ := ha f
    exact ⟨(e.fa.1 s).2.2,(e.fa.2 t).1⟩
  · intro i j f
    obtain ⟨_,s,t⟩ := hb f
    exact ⟨(e.fb.1 s).2.1,(e.fb.2 t).2.2⟩
  · intro i j f
    obtain ⟨_,s,t⟩ := hb f
    exact ⟨(e.fb.1 s).2.2,(e.fb.2 t).1⟩
  · intro i j f
    obtain ⟨_,s,t⟩ := ha f
    exact ⟨(e.fa.1 s).2.1,(e.fa.2 t).2.2⟩

/-- The only extra input needed for expansion is the physical assignment. -/
def Form.expand (f : Form D L U V R A B) (p : Relay D A) (q : Relay D B)
    (dis : ∀ a, p.put.Target a → q.put.Target a → False) : Expansion D L U V R A B where
  l := f.l
  u := f.u
  v := f.v
  r := f.r
  a := p
  b := q
  fa := by
    constructor
    · intro i a g
      obtain ⟨j,t⟩ := (p.paired a).mp ⟨_,g⟩
      have h := (p.path i j).mpr ⟨_,g,t⟩
      exact ⟨(f.outerA h).1,(f.back.right h).1,(f.front.left h).1⟩
    · intro a j t
      obtain ⟨i,g⟩ := (p.paired a).mpr ⟨_,t⟩
      have h := (p.path i j).mpr ⟨_,g,t⟩
      exact ⟨(f.front.left h).2,(f.outerA h).2,(f.back.right h).2⟩
  fb := by
    constructor
    · intro i a g
      obtain ⟨j,t⟩ := (q.paired a).mp ⟨_,g⟩
      have h := (q.path i j).mpr ⟨_,g,t⟩
      exact ⟨(f.outerB h).1,(f.front.right h).1,(f.back.left h).1⟩
    · intro a j t
      obtain ⟨i,g⟩ := (q.paired a).mpr ⟨_,t⟩
      have h := (q.path i j).mpr ⟨_,g,t⟩
      exact ⟨(f.back.left h).2,(f.outerB h).2,(f.front.right h).2⟩
  c := by
    refine ⟨dis,?_,?_⟩
    · rintro i ⟨a,g⟩ ⟨b,t⟩
      obtain ⟨j,s⟩ := (p.paired a).mp ⟨_,g⟩
      obtain ⟨k,u⟩ := (q.paired b).mpr ⟨_,t⟩
      exact f.ba ((q.path k i).mpr ⟨_,u,t⟩) ((p.path i j).mpr ⟨_,g,s⟩)
    · rintro i ⟨a,g⟩ ⟨b,t⟩
      obtain ⟨j,s⟩ := (q.paired a).mp ⟨_,g⟩
      obtain ⟨k,u⟩ := (p.paired b).mpr ⟨_,t⟩
      exact f.ab ((p.path k i).mpr ⟨_,u,t⟩) ((q.path i j).mpr ⟨_,g,s⟩)

abbrev Sub := @Expansion.Sub W

theorem Form.shrink (f : Form D L U V R A B) (x : Sub X A) (y : Sub Y B) :
    Form D L U V R X Y := by
  exact ⟨f.l,f.u,f.v,f.r,fun _ _ g => f.a (x g),fun _ _ g => f.b (y g),
    fun _ _ _ g h => f.ab (x g) (y h),fun _ _ _ g h => f.ba (y g) (x h),
    fun _ _ g => f.outerA (x g),fun _ _ g => f.outerB (y g),
    ⟨fun _ _ g => f.front.left (x g),fun _ _ g => f.front.right (y g)⟩,
    ⟨fun _ _ g => f.back.left (y g),fun _ _ g => f.back.right (x g)⟩⟩

def single (i j : W) (n : i ≠ j) : Layer W where
  gate a b := a = i ∧ b = j
  out_eq g h := g.2.trans h.2.symm
  in_eq g h := g.1.trans h.1.symm
  separate g h := n (h.1.symm.trans g.2)

def del (A : Layer W) (i : W) := A.filter fun x _ => x ≠ i

theorem subDel : Sub (del A i) A := fun _ _ g => g.1
theorem subSelf : Sub A A := fun _ _ g => g

theorem freed (g : A.gate i j) : (del A i).Idle i ∧ (del A i).Idle j :=
  ⟨⟨fun ⟨_,h⟩ => h.2 rfl, fun ⟨_,h⟩ => A.separate h.1 g⟩,
   ⟨fun ⟨_,h⟩ => A.separate g h.1,fun ⟨_,h⟩ => h.2 (A.in_eq h.1 g)⟩⟩

theorem space (n : i ≠ j) (a : U.Idle i) (b : U.Idle j) : U.Apart (single i j n) := by
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨a,b⟩

theorem oneOnly (n : i ≠ j) (d : D i ∧ D j) : Only D (single i j n) := by
  rintro _ _ ⟨rfl,rfl⟩
  exact d

theorem apartAct (h : U.Apart X) (s : State W) :
    X.act (U.act s) = U.act (X.act s) :=
  commute (fun _ _ _ g t => (h t).1.2 ⟨_,g⟩) (fun _ _ _ t g => (h t).2.1 ⟨_,g⟩) s

theorem decompose (g : A.gate i j) :
    A = (del A i).join (single i j (ne g)) (space _ (freed g).1 (freed g).2) := by
  have eq : A.gate = ((del A i).join (single i j (ne g))
      (space _ (freed g).1 (freed g).2)).gate := by
    funext a b
    apply propext
    constructor
    · intro t
      by_cases e : a = i
      · subst a; exact .inr ⟨rfl,A.out_eq t g⟩
      exact .inl ⟨t,e⟩
    · rintro (t|⟨rfl,rfl⟩)
      · exact t.1
      · exact g
  generalize (_ : Layer W).join _ _ = M at eq ⊢
  cases A; cases M; simp_all

theorem peel (g : A.gate i j) (s : State W) :
    A.act s = (single i j (ne g)).act ((del A i).act s) :=
  (congrArg (fun m : Layer W => m.act s) (decompose g)).trans (join_act _ _)

theorem peel' (g : A.gate i j) (s : State W) :
    A.act s = (del A i).act ((single i j (ne g)).act s) :=
  (peel g s).trans (apartAct (space _ (freed g).1 (freed g).2) s)

theorem Slot.add (h : Slot U A B) {n : i ≠ j} (z : U.Apart (single i j n))
    (ai : ¬A.Target i) (aj : A.Idle j) (bi : B.Idle i) (bj : ¬B.Source j) :
    Slot (U.join _ z) A B := by
  constructor
  · intro x y g
    obtain ⟨a,b,c⟩ := h.left g
    refine ⟨?_,?_,?_⟩
    · rintro ⟨_,t|⟨_,rfl⟩⟩
      · exact a ⟨_,t⟩
      · exact aj.1 ⟨_,g⟩
    · rintro ⟨_,t|⟨rfl,_⟩⟩
      · exact b ⟨_,t⟩
      · exact ai ⟨_,g⟩
    · rintro ⟨_,t|⟨_,rfl⟩⟩
      · exact c ⟨_,t⟩
      · exact aj.2 ⟨_,g⟩
  · intro x y g
    obtain ⟨⟨a,b⟩,c⟩ := h.right g
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨_,t|⟨rfl,_⟩⟩
      · exact a ⟨_,t⟩
      · exact bi.1 ⟨_,g⟩
    · rintro ⟨_,t|⟨_,rfl⟩⟩
      · exact b ⟨_,t⟩
      · exact bj ⟨_,g⟩
    · rintro ⟨_,t|⟨rfl,_⟩⟩
      · exact c ⟨_,t⟩
      · exact bi.2 ⟨_,g⟩

variable [Fintype W]

theorem addCost {n : i ≠ j} (z : U.Apart (single i j n)) :
    (U.join _ z).cost = U.cost + 1 := by
  have eq : (U.join _ z).edges = insert (i,j) U.edges := by
    ext ⟨a,b⟩
    simp [join,single,or_comm]
  have no : (i,j) ∉ U.edges := fun h => (z (show (single i j n).gate i j from
    ⟨rfl,rfl⟩)).1.1 ⟨_,mem_edges.mp h⟩
  unfold cost
  rw [eq,Finset.card_insert_of_notMem no]

theorem delCost (g : A.gate i j) : A.cost = (del A i).cost + 1 :=
  (congrArg Layer.cost (decompose g)).trans (addCost _)

end
end Q1Grover.Borrowed.Width
