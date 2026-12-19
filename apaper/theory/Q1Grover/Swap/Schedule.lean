import Q1Grover.Swap.Trace

/-! Assemble a matching schedule from independent choices on disjoint
transpositions. The order on the wires only selects one representative
of each pair. -/

namespace Q1Grover.Borrowed.Swap
open Layer
variable {W : Type} {p : Equiv.Perm W} {R : Slots W} {i j : W}

abbrev Word (W : Type) := Fin 5 → Layer W

noncomputable def run5 (L : Word W) (x : State W) :=
  (L 4).act ((L 3).act ((L 2).act ((L 1).act ((L 0).act x))))

def Works (p : Equiv.Perm W) (L : Word W) := ∀ x, run5 L x = x ∘ p

def Fits (R : Slots W) (L : Word W) := ∀ r i j, (L r).gate i j → R r i j

def Feasible (p : Equiv.Perm W) (R : Slots W) := ∃ L, Works p L ∧ Fits R L

structure Timing where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  first : Bool

def Timing.ordered (u : Timing) := u.a < u.b ∧ u.b < u.c

-- True denotes the lower-numbered wire of a pair and false the other.
def Timing.sends (u : Timing) (r : Fin 5) (side : Bool) :=
  if u.first = side then r == u.a || r == u.c else r == u.b

private theorem exclusive (u : Timing) (h : u.ordered) (r : Fin 5) :
    ¬ (u.sends r true = true ∧ u.sends r false = true) := by
  rcases u with ⟨a,b,c,s⟩
  cases s <;> simp [Timing.ordered,Timing.sends] at * <;> omega

private def Permitted (R : Slots W) (i j : W) (u : Timing) :=
  u.ordered ∧ ∀ r, (u.sends r true = true → R r i j) ∧ (u.sends r false = true → R r j i)

private theorem plan (h : Triple R i j) : ∃ u, Permitted R i j u := by
  rcases h with ⟨a,b,c,x,y,f,g,h⟩ | ⟨a,b,c,x,y,f,g,h⟩
  · refine ⟨⟨a,b,c,true⟩,⟨x,y⟩,fun r => ?_⟩
    change ((r == a || r == c) = true → R r i j) ∧ ((r == b) = true → R r j i)
    simp only [Bool.or_eq_true,beq_iff_eq]
    exact ⟨by rintro (rfl|rfl) <;> assumption,by rintro rfl; assumption⟩
  refine ⟨⟨a,b,c,false⟩,⟨x,y⟩,fun r => ?_⟩
  change ((r == b) = true → R r i j) ∧ ((r == a || r == c) = true → R r j i)
  simp only [Bool.or_eq_true,beq_iff_eq]
  exact ⟨by rintro rfl; assumption,by rintro (rfl|rfl) <;> assumption⟩

-- The two-wire truth table covers both directions and all ten ways to
-- insert the two idle slots.
private def step (u : Timing) (r : Fin 5) (z : Bool × Bool) :=
  (if u.sends r false then z.1 ^^ z.2 else z.1,
   if u.sends r true then z.2 ^^ z.1 else z.2)

private theorem effect (u : Timing) (h : u.ordered) (x y : Bool) :
    step u 4 (step u 3 (step u 2 (step u 1 (step u 0 (x,y))))) = (y,x) := by
  rcases u with ⟨a,b,c,f⟩
  have test : ∀ a b c : Fin 5, a < b → b < c → ∀ f x y : Bool,
      let v : Timing := ⟨a,b,c,f⟩
      step v 4 (step v 3 (step v 2 (step v 1 (step v 0 (x,y))))) = (y,x) :=
    by decide +kernel
  exact test a b c h.1 h.2 f x y

variable [LinearOrder W] {L : Word W}

/-- Only partner edges occur, with precisely the indicated three slots
on each nontrivial pair. No edges touch fixed points. -/
def Simple (p : Equiv.Perm W) (L : Word W) :=
  (∀ r i j, (L r).gate i j → p i = j) ∧
  ∀ i, i < p i → ∃ u : Timing, u.ordered ∧
    ∀ r, ((L r).gate i (p i) ↔ u.sends r true = true) ∧
      ((L r).gate (p i) i ↔ u.sends r false = true)

private theorem update (h : Simple p L) {r : Fin 5} {b : Bool} (e : p j = i)
    (w : (L r).gate j i ↔ b = true) (x : State W) :
    (L r).act x i = if b then x i ^^ x j else x i := by
  split
  · exact hit (w.mpr ‹_›) _
  apply keep
  rintro ⟨k,g⟩
  cases p.injective ((h.1 r k i g).trans e.symm)
  exact ‹b ≠ true› (w.mp g)

theorem Simple.works (h : Simple p L) (inv : Function.Involutive p) : Works p L := by
  intro x
  have pair (i) (hi : i < p i) : (run5 L x i,run5 L x (p i)) = (x (p i),x i) := by
    obtain ⟨u,t,g⟩ := h.2 i hi
    have go (r) (y : State W) :
        ((L r).act y i,(L r).act y (p i)) = step u r (y i,y (p i)) :=
      congrArg₂ Prod.mk (update h (inv i) (g r).2 y) (update h rfl (g r).1 y)
    unfold run5
    rw [go,go,go,go,go,effect u t]
  funext i
  change run5 L x i = x (p i)
  rcases lt_trichotomy i (p i) with lt | eq | gt
  · exact congrArg Prod.fst (pair i lt)
  · have idle (r) : ¬ (L r).Target i := by
      rintro ⟨j,g⟩
      exact ne g (p.injective ((h.1 r _ _ g).trans eq))
    simp only [run5,keep (idle _),← eq]
  have e := congrArg Prod.snd (pair (p i) (by rw [inv]; exact gt))
  simpa only [inv i] using e

/-- The choices on distinct transpositions can always be superposed. -/
theorem assemble (inv : Function.Involutive p) (ok : ∀ i, i < p i → Triple R i (p i)) :
    ∃ L, Simple p L ∧ Fits R L := by
  have pick (i : W) : ∃ u, i < p i → Permitted R i (p i) u := by
    by_cases a : i < p i
    · obtain ⟨u,h⟩ := plan (ok i a)
      exact ⟨u,fun _ => h⟩
    exact ⟨⟨0,1,2,true⟩,fun z => (a z).elim⟩
  choose u hp using pick
  let L (r : Fin 5) : Layer W := {
    gate := fun i j => p i = j ∧
      ((i < j ∧ (u i).sends r true = true) ∨ (j < i ∧ (u j).sends r false = true))
    out_eq := fun a b => a.1.symm.trans b.1
    in_eq := fun a b => p.injective (a.1.trans b.1.symm)
    separate := by
      rintro i j k ⟨rfl,x⟩ ⟨rfl,y⟩
      rw [inv i] at y
      rcases x with ⟨a,b⟩|⟨a,b⟩ <;> rcases y with ⟨c,d⟩|⟨c,d⟩
      · exact lt_asymm a c
      · exact exclusive _ (hp i a).1 r ⟨b,d⟩
      · exact exclusive _ (hp (p i) (by rw [inv]; exact a)).1 r ⟨d,b⟩
      exact lt_asymm a c }
  refine ⟨L,⟨fun _ _ _ g => g.1,?_⟩,?_⟩
  · intro i lt
    refine ⟨u i,(hp i lt).1,fun r => ?_⟩
    simp [L,inv i,lt,not_lt.mpr lt.le]
  rintro r i j ⟨rfl,⟨lt,a⟩|⟨lt,a⟩⟩
  · exact ((hp i lt).2 r).1 a
  have z := ((hp (p i) (by rw [inv]; exact lt)).2 r).2 a
  rwa [inv] at z

end Q1Grover.Borrowed.Swap
