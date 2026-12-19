import Q1Grover.BorrowedProbeModel

/-! A sound local filter for the two outer matchings. At one site a
matching can change only one of the two masks. If both masks differ,
one side must change the primal and the other side the dual. Each change
uses a row which is still possible somewhere on that side.

We use bitsets for sets of *individual* row masks, never for the space
of all pairs of matchings. The overapproximations need only be sound. -/

namespace Q1Grover.Borrowed.Probe

open Port

abbrev Domains (n : Nat) := Fin n → List (Port n)
variable {n : Nat}
def sites : List (Fin n) := List.finRange n
def ports : List (Port n) := free :: (sites.map src ++ sites.map dst)
def initial (i : Fin n) : List (Port n) := ports.filter fun s => s != src i && s != dst i
def Fits (d : Domains n) (l : Profile n) := ∀ i, l i ∈ d i

theorem mem_ports (s : Port n) : s ∈ ports := by
  cases s <;> simp [ports,sites]

variable {W : Type} {e : Fin n → W} {L U V R : Layer W} {l r : Profile n}
  {a b z : Board n} {i j k : Fin n}

theorem initial_fits (h : Describes e L l) : Fits initial l := by
  intro i
  refine List.mem_filter.mpr ⟨mem_ports _,?_⟩
  rw [Bool.and_eq_true]
  constructor
  · exact bne_iff_ne.mpr fun s => Layer.ne ((h.src i i).mp s) rfl
  · exact bne_iff_ne.mpr fun s => Layer.ne ((h.dst i i).mp s) rfl

/-- When i uses j, the status at j is forced and no other site can use j. -/
def allows (i : Fin n) (s : Port n) (k : Fin n) (t : Port n) : Bool :=
  match s with
  | free => true
  | src j => if j == k then t == dst i else t != src j && t != dst j
  | dst j => if j == k then t == src i else t != src j && t != dst j

def compatible (i : Fin n) (s : Port n) (k : Fin n) (t : Port n) : Bool :=
  if i == k then s == t else allows i s k t && allows k t i s

private theorem permits (h : Describes e L l) (ne : i ≠ k) :
    allows i (l i) k (l k) = true := by
  have flip (u v : Fin n) : l u = src v ↔ l v = dst u := (h.src u v).trans (h.dst v u).symm
  cases eq : l i with
  | free => rfl
  | src j =>
    have hj := (flip _ _).mp eq
    by_cases e : j = k
    · subst k; simp [allows,hj]
    simp only [allows, beq_iff_eq, e, ↓reduceIte, Bool.and_eq_true, bne_iff_ne]
    exact ⟨fun g => ne (Port.dst.inj (hj.symm.trans ((flip _ _).mp g))),
      fun g => by cases hj.symm.trans ((flip _ _).mpr g)⟩
  | dst j =>
    have hj := (flip _ _).mpr eq
    by_cases e : j = k
    · subst k; simp [allows,hj]
    simp only [allows, beq_iff_eq, e, ↓reduceIte, Bool.and_eq_true, bne_iff_ne]
    exact ⟨(fun g => by cases hj.symm.trans ((flip _ _).mp g)),
      fun g => ne (Port.src.inj (hj.symm.trans ((flip _ _).mpr g)))⟩

theorem compatible_of (h : Describes e L l) (i k : Fin n) :
    compatible i (l i) k (l k) = true := by
  by_cases eq : i = k
  · subst k; simp [compatible]
  simp [compatible,eq,permits h eq,permits h (Ne.symm eq)]

def unionBits {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => f x ||| acc) 0

theorem bit_union {α : Type} {xs : List α} {f : α → Nat} {x : α} {v : Nat}
    (m : x ∈ xs) (h : (f x).testBit v = true) : (unionBits xs f).testBit v = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change (f a ||| unionBits xs f).testBit v = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl h
    · exact .inr (ih m)

def supported (d : Domains n) (i : Fin n) (s : Port n) : Bool :=
  sites.all fun k => (d k).any (compatible i s k)

def possibleBits (a : Board n) (d : Domains n) (i : Fin n) (s : Port n) (get : Row → Nat) : Nat :=
  unionBits sites fun k => unionBits (d k) fun t =>
    if compatible i s k t then 2 ^ get (row a k t) else 0

def masks (a : Board n) (d : Domains n) (i : Fin n) (s : Port n) : Row :=
  (possibleBits a d i s Prod.fst, possibleBits a d i s Prod.snd)

def Covers (m : Row) (a : Board n) :=
  ∀ k, m.1.testBit (a k).1 = true ∧ m.2.testBit (a k).2 = true

theorem support_of {d : Domains n} (h : Describes e L l) (f : Fits d l) (i : Fin n) :
    supported d i (l i) = true :=
  List.all_eq_true.mpr fun k _ => List.any_eq_true.mpr ⟨_,f k,compatible_of h i k⟩

theorem covers_of {d : Domains n} (h : Describes e L l) (f : Fits d l) (a : Board n) (i : Fin n) :
    Covers (masks a d i (l i)) (after a l) := by
  intro k
  have bit (get : Row → Nat) :
      (possibleBits a d i (l i) get).testBit (get (after a l k)) = true := by
    apply bit_union (show k ∈ sites from List.mem_finRange k)
    apply bit_union (f k)
    rw [if_pos (compatible_of h i k)]
    exact Nat.testBit_two_pow_self
  exact ⟨bit Prod.fst,bit Prod.snd⟩

def agree (x y m n : Row) : Bool :=
  let f := x.1 ^^^ y.1
  let h := x.2 ^^^ y.2
  x.1 == y.1 || x.2 == y.2 ||
    (m.1.testBit f && n.2.testBit h) || (n.1.testBit f && m.2.testBit h)

private theorem delta {u v w : Nat} (h : u ^^^ w = v) : u ^^^ v = w := by
  rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem meet {m n : Row} (hm : Covers m a) (hn : Covers n b)
    (p : Path e L U a z j) (q : Path e R V b z j) : agree (a j) (b j) m n = true := by
  have same (eq : (a j).1 = (b j).1 ∨ (a j).2 = (b j).2) :
      agree (a j) (b j) m n = true := by
    rcases eq with eq|eq <;> simp [agree,eq]
  rcases p with pa | ⟨u,⟨pa,_⟩|⟨pa,_⟩⟩ <;>
    rcases q with qb | ⟨v,⟨qb,_⟩|⟨qb,_⟩⟩ <;>
    have eq := pa.symm.trans qb
  · exact same (.inl (congrArg Prod.fst eq))
  · have t := congrArg Prod.snd eq; exact same (.inr t)
  · have t := congrArg Prod.fst eq; exact same (.inl t)
  · have t := congrArg Prod.snd eq; exact same (.inr t)
  · have t := congrArg Prod.snd eq; exact same (.inr t)
  · have f : (a j).1 ^^^ (b j).1 = (a u).1 := delta (congrArg Prod.fst eq)
    have h : (a j).2 ^^^ (b j).2 = (b v).2 :=
      (Nat.xor_comm _ _).trans (delta (congrArg Prod.snd eq.symm))
    simp [agree,f,h,(hm u).1,(hn v).2]
  · have t := congrArg Prod.fst eq; exact same (.inl t)
  · have f : (a j).1 ^^^ (b j).1 = (b v).1 :=
      (Nat.xor_comm _ _).trans (delta (congrArg Prod.fst eq.symm))
    have h : (a j).2 ^^^ (b j).2 = (a u).2 := delta (congrArg Prod.snd eq)
    simp [agree,f,h,(hn v).1,(hm u).2]
  · have t := congrArg Prod.fst eq; exact same (.inl t)

def pair (b : Board n) (d g : Domains n) (i : Fin n) (s t : Port n) : Bool :=
  supported d i s && supported g i t &&
    agree (row start i s) (row b i t) (masks start d i s) (masks b g i t)

/-- Shrinking tables are certificate data. Each removed pair must violate
a local necessary condition. Keeping extra pairs never harms soundness. -/
def check (b : Board n) (d g d' g' : Domains n) : Bool :=
  sites.all fun i => (d i).all fun s => (g i).all fun t =>
    ((d' i).contains s && (g' i).contains t) || !pair b d g i s t

theorem shrink {d g d' g' : Domains n} (test : check b d g d' g' = true)
    (obs : Local b e L U V R l r z) (fit : Fits d l ∧ Fits g r) :
    Fits d' l ∧ Fits g' r := by
  have both (i : Fin n) : l i ∈ d' i ∧ r i ∈ g' i := by
    have meetRow := meet (covers_of obs.left fit.1 start i)
      (covers_of obs.right fit.2 b i) (obs.front i) (obs.back i)
    have keep : pair b d g i (l i) (r i) = true := by
      rw [pair,Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨support_of obs.left fit.1 i,support_of obs.right fit.2 i⟩,meetRow⟩
    have h := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp test i (List.mem_finRange i)) _ (fit.1 i)) _ (fit.2 i)
    simpa [keep] using h
  exact ⟨fun i => (both i).1,fun i => (both i).2⟩

end Q1Grover.Borrowed.Probe
