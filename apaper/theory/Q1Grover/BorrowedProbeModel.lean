import Q1Grover.BorrowedTableModel

/-! Observe a finite data block in an ambient wire set of arbitrary size.
Each site records two projected rows: primal and inverse transpose. A free
port means "no partner in the block"; it can have a partner outside. -/
namespace Q1Grover.Borrowed.Probe

abbrev Row := Nat × Nat
abbrev Board (n : Nat) := Fin n → Row

inductive Port (n : Nat)
  | free
  | src (k : Fin n)
  | dst (k : Fin n)
  deriving DecidableEq

abbrev Profile (n : Nat) := Fin n → Port n

variable {n : Nat} {W : Type}

def start : Board n := fun i => (2 ^ i.val, 2 ^ i.val)
def finish (m h : Fin n → Nat) : Board n := fun i => (m i, h i)
def addF (a b : Row) : Row := (a.1 ^^^ b.1, a.2)
def addH (a b : Row) : Row := (a.1, a.2 ^^^ b.2)

def row (a : Board n) (i : Fin n) : Port n → Row
  | .free => a i
  | .src k => addH (a i) (a k)
  | .dst k => addF (a i) (a k)

def after (a : Board n) (l : Profile n) : Board n := fun i => row a i (l i)

def inside (e : Fin n → W) (w : W) := ∃ j, e j = w

structure Describes (e : Fin n → W) (L : Layer W) (l : Profile n) : Prop where
  src : ∀ i j, l i = .src j ↔ L.gate (e i) (e j)
  dst : ∀ i j, l i = .dst j ↔ L.gate (e j) (e i)

def Pass (e : Fin n → W) (L U : Layer W) (i j : Fin n) :=
  ∃ w, ¬inside e w ∧ L.gate (e i) w ∧ U.gate w (e j)

/-- Each change of a projected row uses an internal gate (fixing both
endpoints), or a two-step path through one outside wire. -/
def Path (e : Fin n → W) (L U : Layer W) (a z : Board n) (j : Fin n) : Prop :=
  z j = a j ∨ ∃ i,
    (z j = addF (a j) (a i) ∧
      (Pass e L U i j ∨ (U.gate (e i) (e j) ∧ z i = addH (a i) (a j)))) ∨
    (z j = addH (a j) (a i) ∧
      (Pass e U L j i ∨ (U.gate (e j) (e i) ∧ z i = addF (a i) (a j))))

structure Local (b : Board n) (e : Fin n → W) (L U V R : Layer W)
    (l r : Profile n) (z : Board n) : Prop where
  left : Describes e L l
  right : Describes e R r
  front : ∀ j, Path e L U (after start l) z j
  back : ∀ j, Path e R V (after b r) z j

def Observation (b : Board n) (e : Fin n → W) (L U V R : Layer W) : Prop :=
  ∃ l r z, Local b e L U V R l r z

end Q1Grover.Borrowed.Probe
