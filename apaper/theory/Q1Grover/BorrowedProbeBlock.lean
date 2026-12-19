import Q1Grover.BorrowedProbePaths
import Q1Grover.BorrowedTable
import Q1Grover.BorrowedWorst

/-! A finite certificate, checked by reduction, implies a lower bound
even inside a larger circuit. Matching lists supply the upper bound. -/
namespace Q1Grover.Borrowed.Probe
open Combine Port
variable {n k : Nat}

/- Signed codes are used only for certificate data. Zero means no internal
partner, -(i+1) controls i, and i+1 receives from i. An omitted or invalid
entry cannot compromise soundness: every removal is checked. -/
def entry {α : Type} (fallback : α) : List α → Nat → α
  | [], _ => fallback
  | h :: _, 0 => h
  | _ :: t, i+1 => entry fallback t i

def decode : Int → Port n
  | .ofNat 0 => free
  | .ofNat (i+1) => if h : i < n then dst ⟨i,h⟩ else free
  | .negSucc i => if h : i < n then src ⟨i,h⟩ else free

def dom (xs : List (List Int)) : Domains n := fun i => (entry [] xs i.val).map decode
def profile (xs : List Int) : Profile n := fun i => decode (entry 0 xs i.val)
def rows (xs : List Nat) (i : Fin n) : Nat := entry 0 xs i.val

structure Certificate (b : Board n) (k : Nat) where
  first : Profile n
  last : Profile n
  u : Domains n
  v : Domains n
  changes : List (Domains n × Domains n)
  x : Fin k → Fin n
  y : Fin k → Fin n
  p : Fin k → Fin n
  q : Fin k → Fin n
  depth : Nat

namespace Certificate
variable {b : Board n} (c : Certificate b k)

def filters := rounds b c.u c.v initial initial c.changes
def outerCheck := testOuter c.depth b c.first c.last c.u c.v
def paths := (List.finRange k).all fun i =>
  checkPath c.depth b c.first c.last (c.x i) (c.y i) (c.p i) (c.q i)

structure Verified : Prop where
  shrink : c.filters = true
  unique : c.outerCheck = true
  forced : c.paths = true
  distinct : ∀ i j, c.x i = c.x j → i = j

variable {W : Type} {e : Fin n → W} {L U V R : Layer W}

theorem outer_eq (h : c.Verified) {l r : Profile n} {z : Board n}
    (obs : Local b e L U V R l r z) :
    l = c.first ∧ r = c.last :=
  outer h.unique obs (fits_of h.shrink obs)

theorem fixed (h : c.Verified) (inj : Function.Injective e)
    (obs : Observation b e L U V R) (i : Fin k) :
    Fixed e L U V R (c.x i) (c.y i) (c.p i) (c.q i) := by
  obtain ⟨l,r,z,o⟩ := obs
  obtain ⟨rfl,rfl⟩ := c.outer_eq h o
  exact fixed_of inj o (List.all_eq_true.mp h.forced i (List.mem_finRange i))

theorem hard {m d : Fin n → Nat} (cert : Certificate (finish m d) k)
    {F : State (Fin n) → State (Fin n)} (model : Table.Model F m d)
    (upper : ∃ L U V R : Layer (Fin n ⊕ Fin k), ∀ s,
      run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr))
    (h : cert.Verified) : Hard F k := by
  refine ⟨model.zero,model.nontrivial,upper,?_⟩
  intro W e L U V R inj act pres
  have f := cert.fixed h inj (observe model inj act pres)
  obtain ⟨a,ha,all⟩ := isolated inj pres (fun i j => h.distinct i j) f
  refine ⟨a,ha,fun i => ?_⟩
  obtain ⟨out,g,_,_,_,row,col⟩ := all i
  exact ⟨out,⟨_,.inl g⟩,row,col⟩

theorem block {m d : Fin n → Nat} (cert : Certificate (finish m d) k)
    (h : cert.Verified) (l u v r : BorrowedExample.Layer (n+k))
    (test : Table.Checks (k := k) m d l u v r) : Block n k := by
  obtain ⟨F,model,upper⟩ := Table.realize m d l u v r test
  exact ⟨Fin n,inferInstance,F,Fintype.card_fin n,cert.hard model upper h⟩

end Certificate
end Q1Grover.Borrowed.Probe
