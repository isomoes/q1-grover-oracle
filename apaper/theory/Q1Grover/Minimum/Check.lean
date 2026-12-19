import Q1Grover.Minimum.Model
import Q1Grover.BorrowedProbeOuter

/-! A five-layer obstruction on a data block of size n. The loops range
over data positions only. A profile in the second layer describes changes
of projected rows; its partner need not be an actual internal gate. -/
namespace Q1Grover.Borrowed.Minimum
open Probe Port
variable {n : Nat}

/-- Both observed actions can be computed directly from a data word. -/
def output (w : Word n) : Board n :=
  finish (w.foldl BorrowedExample.step Table.basis)
    ((w.map fun l => l.map Prod.swap).foldl BorrowedExample.step Table.basis)

/-- If a reference to k were internal, k itself would have to undergo
the complementary change. Without it a two-step exterior path is forced. -/
def forcedAt (x : Board n) (j : Fin n) (s : Port n) (k : Fin n) (v : Row) :=
  match s with
  | free => false
  | src i => i == k && v != addF (x k) (x j)
  | dst i => i == k && v != addH (x k) (x j)

def forced (x : Board n) (p : Profile n) (j k : Fin n) :=
  forcedAt x j (p j) k (after x p k)

def distinct (x : Board n) (p : Profile n) :=
  sites.all fun k => sites.all fun i =>
    !forced x p i k || sites.all fun j => i == j || !forced x p j k

def spare (x : Board n) (l p : Profile n) (k : Fin n) :=
  l k == free && sites.all fun j => !forced x p j k

/-- At the inner cut a row on any wire is zero, a first-step data row, a
second-step data row, or a sum with an unspent first-step exterior source. -/
def accepts (x : Board n) (l p : Profile n) (get : Row → Nat) (v : Nat) :=
  v == 0 || sites.any fun i =>
    get (x i) == v || get (after x p i) == v ||
      (spare x l p i && sites.any fun j => get (x i) ^^^ get (x j) == v)

def supportedDiff (x : Board n) (l p : Profile n) (d : Row) :=
  accepts x l p Prod.fst d.1 && accepts x l p Prod.snd d.2

def delta (a b : Row) : Row := (a.1 ^^^ b.1, a.2 ^^^ b.2)

def supportedBoth (x y : Board n) (l r p q : Profile n) :=
  distinct x p && distinct y q && sites.all fun i =>
    let d := delta (after x p i) (after y q i)
    supportedDiff x l p d && supportedDiff y r q d

/-- Before fixing the second profile it suffices to test the sum of at
most two first-step rows. Bit k denotes availability of mask k. -/
def loose (x : Board n) (get : Row → Nat) :=
  1 ||| unionBits sites fun i =>
    2 ^ get (x i) ||| unionBits sites fun j => 2 ^ (get (x i) ^^^ get (x j))

def bounds (x : Board n) : Row := (loose x Prod.fst, loose x Prod.snd)

def unchanged (a b m h : Row) :=
  let d := delta a b
  (a.1 == b.1 && m.2.testBit d.2 && h.2.testBit d.2) ||
    (a.2 == b.2 && m.1.testBit d.1 && h.1.testBit d.1)

abbrev Pairs (n : Nat) := Fin n → List (Port n × Port n)

def options (x y : Board n) : Pairs n :=
  let m := bounds x
  let h := bounds y
  fun i => ports.flatMap fun s =>
    (ports.filter fun t => unchanged (row x i s) (row y i t) m h).map fun t => (s,t)

/-- When selecting one more site, prune forced paths whose starting
point was already occupied by the outer matching. -/
def attach (x : Board n) (l p : Profile n) (i : Fin n) (s : Port n) (js : List (Fin n)) :=
  (l i == free || !forcedAt x i s i (row x i s)) && js.all fun j =>
    (l j == free || !forcedAt x i s j (after x p j)) &&
    (l i == free || !forcedAt x j (p j) i (row x i s))

def insert (p : Profile n) (i : Fin n) (s : Port n) : Profile n :=
  fun j => if j == i then s else p j

def extend (x y : Board n) (l r : Profile n) (ds : Pairs n) :
    List (Fin n) → List (Profile n × Profile n)
  | [] => [(fun _ => free, fun _ => free)]
  | i :: js => (extend x y l r ds js).flatMap fun (p,q) =>
    ((ds i).filter fun (s,t) => attach x l p i s js && attach y r q i t js).map
      fun (s,t) => (insert p i s, insert q i t)

def reject (x y : Board n) (l r : Profile n) :=
  let ds := options x y
  sites.any (fun i => (ds i).isEmpty) ||
    (extend x y l r ds sites.reverse).all fun (p,q) => !supportedBoth x y l r p q

def check (z : Board n) :=
  let layers := grow initial sites
  layers.all fun l => layers.all fun r =>
    reject (after start l) (after z r) l r

end Q1Grover.Borrowed.Minimum
