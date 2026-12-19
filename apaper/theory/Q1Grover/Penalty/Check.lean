import Q1Grover.Minimum.Join

namespace Q1Grover.Borrowed.Sharp.Penalty
open Probe Minimum

def finalBoard : Board 5 :=
  finish (BorrowedExample.five 12 31 26 28 24) (BorrowedExample.five 24 1 3 29 15)

def fee (u : Fin 5 → Bool) := (sites.filter u).length

def sideFee (x : Board 5) (l p : Profile 5) :=
  fee (fun i => !spare x l p i) + fee (fun i => p i != Port.free)

def middleFee (a b : Board 5) := fee (fun i => a i != b i)

def expensive (x y : Board 5) (l r p q : Profile 5) :=
  decide (18 ≤ sideFee x l p + sideFee y r q + middleFee (after x p) (after y q))

def test (l r : Profile 5) :=
  let x := after start l
  let y := after finalBoard r
  let ds := options x y
  sites.any (fun i => (ds i).isEmpty) ||
    (extend x y l r ds sites.reverse).all fun (p,q) =>
      expensive x y l r p q || !supportedBoth x y l r p q

def outer : List (Profile 5) := grow initial sites
def checkRow (l : Profile 5) := outer.all (test l)

end Q1Grover.Borrowed.Sharp.Penalty
