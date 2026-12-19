import Q1Grover.Tradeoff.Intervals

/-! Enumerate matchings from a short initial segment. As soon as a gate
is chosen, reserve both sites. Remaining free sites can be filled later.
Completeness suffices: retaining an extra branch cannot prove a false
lower bound. -/
namespace Q1Grover.Borrowed.Tradeoff.Prefix
open Probe Port

variable {n : Nat} {W : Type} {e : Fin n → W} {L : Layer W}
  {d : Domains n} {l a : Profile n} {i j : Fin n} {rest : List (Fin n)}

def reserve (d : Domains n) (rest : List (Fin n)) (a : Profile n)
    (i j : Fin n) (s t : Port n) : List (Profile n) :=
  if ((a j == free && rest.contains j) || a j == t) && (d j).contains t then
    [fun k => if k == i then s else if k == j then t else a k]
  else []

def put (d : Domains n) (rest : List (Fin n)) (a : Profile n) (i : Fin n) :
    Port n → List (Profile n)
  | free => [a]
  | src j => reserve d rest a i j (src j) (dst i)
  | dst j => reserve d rest a i j (dst j) (src i)

def nextAt (d : Domains n) (rest : List (Fin n)) (a : Profile n) (i : Fin n) :=
  if a i == free then (d i).flatMap (put d rest a i) else [a]

def fill (d : Domains n) (later : List (Fin n)) : List (Fin n) → Profile n → List (Profile n)
  | [], a => [a]
  | i :: is, a => (nextAt d (is ++ later) a i).flatMap (fill d later is)

def pending (l a : Profile n) (rest : List (Fin n)) :=
  ∀ k, a k = l k ∨ (a k = free ∧ k ∈ rest)

private theorem skip (p : pending l a (i :: rest)) (hi : a i = l i) : pending l a rest := by
  intro k
  by_cases h : k = i
  · exact .inl (h ▸ hi)
  exact (p k).imp_right fun t => ⟨t.1,(List.mem_cons.mp t.2).resolve_left h⟩

private theorem reserve_of (p : pending l a (i :: rest)) (f : Fits d l) (ne : i ≠ j)
    {s t : Port n} (hi : l i = s) (hj : l j = t) :
    ∃ c ∈ reserve d rest a i j s t, pending l c rest := by
  have ok : (a j = free ∧ j ∈ rest) ∨ a j = t := by
    rcases p j with h|⟨h,m⟩
    · exact .inr (h.trans hj)
    exact .inl ⟨h,(List.mem_cons.mp m).resolve_left ne.symm⟩
  have yes : (((a j == free && rest.contains j) || a j == t) && (d j).contains t) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
    exact ⟨ok,hj ▸ f j⟩
  rw [reserve,if_pos yes]
  refine ⟨_,List.mem_cons_self,fun k => ?_⟩
  by_cases ki : k = i
  · simp [ki,hi]
  by_cases kj : k = j
  · simp [kj,hj,ne.symm]
  simp only [beq_iff_eq,ki,kj,↓reduceIte]
  exact (p k).imp_right fun x => ⟨x.1,(List.mem_cons.mp x.2).resolve_left ki⟩

private theorem advance (h : Describes e L l) (f : Fits d l)
    (p : pending l a (i :: rest)) :
    ∃ c ∈ nextAt d rest a i, pending l c rest := by
  by_cases eq : a i = free
  · simp only [nextAt,eq,beq_self_eq_true,↓reduceIte]
    suffices ∃ c ∈ put d rest a i (l i), pending l c rest by
      obtain ⟨c,hc,m⟩ := this
      exact ⟨c,List.mem_flatMap.mpr ⟨_,f i,hc⟩,m⟩
    cases u : l i with
    | free => exact ⟨_,List.mem_cons_self,skip p (eq.trans u.symm)⟩
    | src j =>
      have g := (h.src i j).mp u
      exact reserve_of p f (fun t => Layer.ne g (congrArg e t)) u ((h.dst j i).mpr g)
    | dst j =>
      have g := (h.dst i j).mp u
      exact reserve_of p f (fun t => Layer.ne g (congrArg e t.symm)) u ((h.src j i).mpr g)
  rw [nextAt,if_neg (by simpa using eq)]
  exact ⟨_,List.mem_cons_self,skip p ((p i).resolve_right fun t => eq t.1)⟩

theorem fill_of (h : Describes e L l) (f : Fits d l)
    (xs : List (Fin n)) (p : pending l a (xs ++ rest)) :
    ∃ c ∈ fill d rest xs a, pending l c rest := by
  induction xs generalizing a with
  | nil => exact ⟨a,List.mem_cons_self,p⟩
  | cons i is ih =>
    obtain ⟨b,hb,t⟩ := advance h f (show pending l a (i :: (is ++ rest)) from p)
    obtain ⟨c,hc,u⟩ := ih t
    exact ⟨c,List.mem_flatMap.mpr ⟨b,hb,hc⟩,u⟩

theorem complete (h : Describes e L l) (f : Fits d l) (p : pending l a rest) :
    l ∈ fill d [] rest a := by
  obtain ⟨c,hc,t⟩ := fill_of (rest := []) h f rest (by simpa using p)
  have eq : c = l := funext fun i => (t i).resolve_right fun x => List.not_mem_nil x.2
  exact eq ▸ hc

def first (u : Domains n) (xs ys : List (Fin n)) := fill u ys xs (fun _ => free)

def test (u : Domains n) (opts : Options n) (ys zs : List (Fin n))
    (ok : Profile n → Profile n → Bool) (a : Profile n) : Bool :=
  (fill u [] ys a).all fun x =>
    (fill (successors opts x) [] zs (fun _ => free)).all (ok x)

theorem cost_bound {k c g depth : Nat} {F : State (Fin n) → State (Fin n)}
    {m h : Fin n → Nat} (model : Table.Model F m h) (cost : Ambient.FourCost F 0 c)
    (e : Fin k ≃ (Fin n ⊕ Fin 0)) (endRows : Board k)
    (seed : ∀ i, pad 0 (Table.basis (n := n)) (e i) = 2 ^ i.val)
    (last : ∀ i, endRows i = (pad 0 m (e i),pad 0 h (e i)))
    {u v : Domains k} {ps : List (Domains k × Domains k)} {opts : Options k}
    (fit : rounds endRows u v initial initial ps = true)
    (check : checkOptions endRows u v opts = true)
    {xs ys zs : List (Fin k)} (left : ∀ i, i ∈ xs ++ ys) (right : ∀ i, i ∈ zs)
    (ok : (first u xs ys).all (test u opts ys zs (accepts depth g endRows)) = true) :
    g ≤ c := by
  obtain ⟨L,U,V,R,act,le⟩ := cost
  obtain ⟨l,r,z,obs⟩ := whole model act e endRows seed last
  have valid := fits_of fit obs
  obtain ⟨a,ha,pa⟩ := fill_of (a := fun _ => free) (rest := ys)
    obs.left valid.1 xs (fun i => .inr ⟨rfl,left i⟩)
  have front := complete obs.left valid.1 pa
  have back := complete (a := fun _ => free) (rest := zs)
    obs.right (fits_successors check obs valid) (fun i => .inr ⟨rfl,right i⟩)
  have pass := List.all_eq_true.mp ok a ha
  have pass' := List.all_eq_true.mp pass l front
  exact (lower e.bijective obs (List.all_eq_true.mp pass' r back)).trans le

end Q1Grover.Borrowed.Tradeoff.Prefix
