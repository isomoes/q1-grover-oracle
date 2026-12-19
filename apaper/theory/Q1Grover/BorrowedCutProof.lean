import Q1Grover.BorrowedCut

/-! A local certificate for the first matching of the five-wire witness.
For every possible pair of outer matchings, compare two sets of possible
midpoint rows at each site. A collision is necessary, never sufficient.
If all five sites pass, check the first matching and rule out no send by
trying each of the 81 possible *internal* second matchings. -/

namespace Q1Grover.Borrowed.Cut

open BorrowedExample (layers dataWires)

def position (p : Row) := p.1 + 32 * p.2
def mark (p : Row) : Nat := 2 ^ position p

/-- Set union as bitwise OR. Only the forward implication is used, so
we do not need to assume bounds on the row masks or injectivity of `position`. -/
def combine (base : Row) (f : Index → Nat) : Nat :=
  mark base ||| f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4

def reachSet (a x : Board) (j : Index) : Nat :=
  combine (x j) fun i =>
    if i != j || x i == a i then mark (primal x i j) ||| mark (dual x i j) else 0

def weakSet (a x : Board) (u : Gates) (j : Index) : Nat :=
  let t := evolve x u j
  combine t fun i => if x i == a i then mark (t.1, t.2 ^^^ (a i).2) else 0

def collide (p q : Index → Nat) : Bool :=
  (List.finRange 5).all fun j => (p j &&& q j) != 0

def first : Gates := [(1,2), (3,4)]

def valid (l r : Gates) : Bool :=
  let x := evolve start l
  let y := reachSet finish (evolve finish r)
  if collide (reachSet start x) y then
    l == first && layers.all fun u => !collide (weakSet start x u) y
  else true

set_option maxHeartbeats 12000000 in
theorem checked : (layers.all fun l => layers.all (valid l)) = true := by decide +kernel

private theorem marked (p : Row) : (mark p).testBit (position p) = true :=
  Nat.testBit_two_pow_self

private theorem combined {p b : Row} {f : Index → Nat}
    (h : p = b ∨ ∃ i, (f i).testBit (position p) = true) :
    (combine b f).testBit (position p) = true := by
  rcases h with rfl | ⟨i, hi⟩
  · simp [combine, marked]
  simp only [combine, Nat.testBit_or, Bool.or_eq_true]
  fin_cases i
  · exact .inl (.inl (.inl (.inl (.inr hi))))
  · exact .inl (.inl (.inl (.inr hi)))
  · exact .inl (.inl (.inr hi))
  · exact .inl (.inr hi)
  · exact .inr hi

theorem Reach.mem {a x : Board} {j : Index} {p : Row} (h : Reach a x j p) :
    (reachSet a x j).testBit (position p) = true := by
  apply combined
  rcases h with h | ⟨i,hi,hp⟩
  · exact .inl h
  refine .inr ⟨i,?_⟩
  have t : (i != j || x i == a i) = true := by simpa using hi
  rcases hp with rfl | rfl <;> simp [t, marked]

theorem Weak.mem {a x : Board} {j : Index} {p : Row} {u : Gates} (h : Weak a x u j p) :
    (weakSet a x u j).testBit (position p) = true := by
  refine combined (p := p) (b := evolve x u j)
    (f := fun i => if x i == a i then mark ((evolve x u j).1, (evolve x u j).2 ^^^ (a i).2)
      else 0) ?_
  rcases h with h | ⟨i,hi,rfl⟩
  · exact .inl h
  exact .inr ⟨i, by simp [hi, marked]⟩

private theorem overlap {p q : Index → Nat} {z : Board}
    (h : ∀ j, (p j).testBit (position (z j)) = true)
    (k : ∀ j, (q j).testBit (position (z j)) = true) : collide p q = true := by
  apply List.all_eq_true.mpr
  intro j _
  have bit : (p j &&& q j).testBit (position (z j)) = true := by simp [h,k]
  apply bne_iff_ne.mpr
  intro eq
  simp [eq] at bit

/-- Four internal endpoints and a send from the only remaining endpoint.
The external wire can be anywhere in the ambient circuit. -/
theorem first_forced {W : Type} {e : Index → W} {L R : Layer W}
    (obs : Observable e L R) :
    L.gate (e 1) (e 2) ∧ L.gate (e 3) (e 4) ∧
    ∃ a, ¬dataWires e a ∧ L.gate (e 0) a := by
  obtain ⟨l,hl,r,hr,inside,_,z,a,b,w⟩ := obs
  have atCut := overlap (fun j => (a j).mem) (fun j => (b j).mem)
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked l hl) r hr
  simp only [valid, atCut, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at check
  obtain ⟨rfl, no⟩ := check
  have l1 := (inside 1 2).mpr (by decide)
  have l3 := (inside 3 4).mpr (by decide)
  refine ⟨l1,l3,?_⟩
  apply Classical.byContradiction
  intro hn
  have ns : NoSend e L := by
    intro i u g
    fin_cases i
    · exact Classical.byContradiction (fun h => hn ⟨u,h,g⟩)
    · exact ⟨2,L.out_eq l1 g⟩
    · exact (L.separate l1 g).elim
    · exact ⟨4,L.out_eq l3 g⟩
    · exact (L.separate l3 g).elim
  obtain ⟨u,hu,c⟩ := w ns
  have impossible := List.all_eq_true.mp no u hu
  rw [overlap (fun j => (c j).mem) (fun j => (b j).mem)] at impossible
  exact Bool.false_ne_true impossible

end Q1Grover.Borrowed.Cut
