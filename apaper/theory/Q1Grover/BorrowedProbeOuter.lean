import Q1Grover.BorrowedProbeInner

/-! Enumerate only those matchings that survive local elimination. Test
the two differences again using the actual rows, then require compatibility
of both internal endpoints at each site. -/

namespace Q1Grover.Borrowed.Probe

open Port
variable {n : Nat}

def grow (d : Domains n) : List (Fin n) → List (Profile n)
  | [] => [fun _ => free]
  | i :: is => (grow d is).flatMap fun l =>
    ((d i).filter fun s => is.all fun k => compatible i s k (l k)).map
      fun s j => if j == i then s else l j

variable {W : Type} {e : Fin n → W} {L U V R : Layer W} {l r : Profile n} {b z : Board n}

theorem grow_complete {d : Domains n} (h : Describes e L l) (f : Fits d l) :
    l ∈ grow d sites := by
  have extend (xs : List (Fin n)) : ∃ a ∈ grow d xs, ∀ i ∈ xs, a i = l i := by
    induction xs with
    | nil => exact ⟨_,List.mem_cons_self,fun _ m => (List.not_mem_nil m).elim⟩
    | cons i is ih =>
      obtain ⟨a,ha,eq⟩ := ih
      refine ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨l i,
        List.mem_filter.mpr ⟨f i,List.all_eq_true.mpr ?_⟩,rfl⟩⟩,?_⟩
      · intro k m
        rw [eq k m]
        exact compatible_of h i k
      · intro j m
        by_cases ji : j = i
        · simp [ji]
        simp [ji,eq j ((List.mem_cons.mp m).resolve_left ji)]
  obtain ⟨a,ha,eq⟩ := extend sites
  have : a = l := funext fun i => eq i (List.mem_finRange i)
  exact this ▸ ha

def known (a : Board n) : Row :=
  (unionBits sites fun i => 2 ^ (a i).1,unionBits sites fun i => 2 ^ (a i).2)

theorem known_covers (a : Board n) : Covers (known a) a := by
  intro i
  have mem : i ∈ sites := List.mem_finRange i
  exact ⟨bit_union (f := fun k => 2 ^ (a k).1) mem Nat.testBit_two_pow_self,
    bit_union (f := fun k => 2 ^ (a k).2) mem Nat.testBit_two_pow_self⟩

def meets (endRows : Board n) (l r : Profile n) : Bool :=
  let a := after start l
  let b := after endRows r
  sites.all fun i => agree (a i) (b i) (known a) (known b)

def unique (d : Nat) (b : Board n) (first last l r : Profile n) : Bool :=
  !meets b l r || (sites.all fun i => l i == first i && r i == last i) ||
    !(sites.all (possible d b l r))

def testOuter (d : Nat) (b : Board n) (first last : Profile n) (u v : Domains n) : Bool :=
  (grow u sites).all fun x => (grow v sites).all (unique d b first last x)

theorem outer {d : Nat} {first last : Profile n} {u v : Domains n}
    (checked : testOuter d b first last u v = true)
    (obs : Local b e L U V R l r z) (fit : Fits u l ∧ Fits v r) :
    l = first ∧ r = last := by
  have certificate := List.all_eq_true.mp (List.all_eq_true.mp checked _
    (grow_complete obs.left fit.1)) _ (grow_complete obs.right fit.2)
  have ok : meets b l r = true := List.all_eq_true.mpr fun i _ =>
    meet (known_covers _) (known_covers _) (obs.front i) (obs.back i)
  have all : sites.all (possible d b l r) = true :=
    List.all_eq_true.mpr fun i _ => possible_of d obs i
  simp only [unique,ok,all,Bool.not_true,Bool.false_or,Bool.or_false,List.all_eq_true,Bool.and_eq_true,
    beq_iff_eq] at certificate
  exact ⟨funext fun i => (certificate i (List.mem_finRange i)).1,
         funext fun i => (certificate i (List.mem_finRange i)).2⟩

/-- A certificate may use arbitrary intermediate supersets. -/
def rounds (b : Board n) (u v : Domains n) :
    Domains n → Domains n → List (Domains n × Domains n) → Bool
  | x, y, [] => check b x y u v
  | x, y, (p,q) :: ps => check b x y p q && rounds b u v p q ps

theorem fits_of {u v : Domains n} {ps : List (Domains n × Domains n)}
    (test : rounds b u v initial initial ps = true) (obs : Local b e L U V R l r z) :
    Fits u l ∧ Fits v r := by
  have go (x y : Domains n) (as : List (Domains n × Domains n))
      (fit : Fits x l ∧ Fits y r) (ok : rounds b u v x y as = true) : Fits u l ∧ Fits v r := by
    induction as generalizing x y with
    | nil => exact shrink ok obs fit
    | cons a _ ih =>
      rw [rounds,Bool.and_eq_true] at ok
      exact ih _ _ (shrink ok.1 obs fit) ok.2
  exact go _ _ _ ⟨initial_fits obs.left,initial_fits obs.right⟩ test

end Q1Grover.Borrowed.Probe
