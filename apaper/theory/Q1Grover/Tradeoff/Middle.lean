import Q1Grover.Tradeoff.Whole
import Q1Grover.BorrowedResidue

/-! A lower bound on all four matchings in a full register.  At the cut
we retain both rows at a wire and follow the mandatory update at its
partner, to any bounded depth.  An impossible choice may survive these
tests; an actual update never fails one. -/
namespace Q1Grover.Borrowed.Tradeoff
open Probe Port

variable {n : Nat} {W : Type} {e : Fin n → W} {L U V R : Layer W}
  {a b z : Board n} {l r : Profile n} {i : Fin n}

def partner (a : Board n) (ok : Fin n → Row → Bool) (i : Fin n) : Port n → Bool
  | free => true
  | src j => i != j && ok j (addF (a j) (a i))
  | dst j => i != j && ok j (addH (a j) (a i))

theorem partner_of {ok : Fin n → Row → Bool} {s : Port n}
    (onto : Function.Surjective e) (h : Uses e L U a z i s)
    (accept : ∀ j, ok j (z j) = true) : partner a ok i s = true := by
  cases s with
  | free => rfl
  | src j =>
    rcases h with ⟨w,no,_⟩|⟨g,eq⟩
    · exact (no (onto w)).elim
    have ne : i ≠ j := fun h => Layer.ne g (congrArg e h)
    simp [partner,ne,← eq,accept]
  | dst j =>
    rcases h with ⟨w,no,_⟩|⟨g,eq⟩
    · exact (no (onto w)).elim
    have ne : i ≠ j := fun h => Layer.ne g (congrArg e h.symm)
    simp [partner,ne,← eq,accept]

def traceRow : Nat → Board n → Board n → Fin n → Row → Bool
  | 0, a, _, i, v => ports.any fun t => row a i t == v
  | d+1, a, b, i, v => ports.any fun t =>
    row a i t == v && partner a (traceRow d b a) i t

variable (onto : Function.Surjective e)
  (p : ∀ i, Path e L U a z i) (q : ∀ i, Path e R V b z i)
include onto p q in
theorem traced (d : Nat) (i : Fin n) : traceRow d a b i (z i) = true := by
  induction d generalizing L U V R a b i with
  | zero =>
    obtain ⟨t,eq,_⟩ := path_port (p i)
    exact List.any_eq_true.mpr ⟨t,mem_ports _,beq_iff_eq.mpr eq.symm⟩
  | succ d ih =>
    obtain ⟨t,eq,g⟩ := path_port (p i)
    refine List.any_eq_true.mpr ⟨t,mem_ports _,?_⟩
    rw [Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr eq.symm,partner_of onto g (ih q p)⟩

def joins (d : Nat) (a b : Board n) (i : Fin n) : Bool :=
  ports.any fun t => traceRow (d+1) b a i (row a i t) &&
    partner a (traceRow d b a) i t

include onto p q in
theorem joins_of (d : Nat) (i : Fin n) : joins d a b i = true := by
  obtain ⟨t,eq,g⟩ := path_port (p i)
  refine List.any_eq_true.mpr ⟨t,mem_ports _,?_⟩
  rw [Bool.and_eq_true]
  refine ⟨?_,partner_of onto g (traced onto q p d)⟩
  rw [← eq]
  exact traced onto q p _ _

/-- Zero, one, or two forced endpoints at a given site in the middle
two slots.  When there is only one, a whole pair of rows must persist
from one of the sides. -/
def weight (d : Nat) (a b : Board n) (i : Fin n) : Nat :=
  if a i == b i then 0
  else if traceRow (d+1) a b i (b i) || traceRow (d+1) b a i (a i) then 1 else 2

private theorem idle_same (h : Path e L U a z i) (idle : U.Idle (e i)) : z i = a i := by
  rcases h with h|⟨j,⟨_,⟨w,_,_,g⟩|⟨g,_⟩⟩|⟨_,⟨w,_,g,_⟩|⟨g,_⟩⟩⟩
  · exact h
  · exact (idle.2 ⟨w,g⟩).elim
  · exact (idle.2 ⟨_,g⟩).elim
  · exact (idle.1 ⟨w,g⟩).elim
  exact (idle.1 ⟨_,g⟩).elim

open Classical in
noncomputable def live (e : Fin n → W) (L : Layer W) (i : Fin n) : Bool :=
  decide (¬L.Idle (e i))

def tick (b : Bool) : Nat := if b then 1 else 0

include onto p q in
theorem weight_le (d : Nat) (i : Fin n) :
    weight d a b i ≤ tick (live e U i) + tick (live e V i) := by
  classical
  by_cases u : U.Idle (e i)
  · have eq := idle_same (p i) u
    have keep := traced onto q p (d+1) i
    rw [eq] at keep
    by_cases v : V.Idle (e i)
    · simp [weight,eq.symm.trans (idle_same (q i) v)]
    simp [weight,keep,tick,live,u,v]
    split <;> decide
  by_cases v : V.Idle (e i)
  · have keep := traced onto p q (d+1) i
    rw [idle_same (q i) v] at keep
    simp [weight,keep,tick,live,u,v]
    split <;> decide
  unfold weight
  split_ifs <;> simp [tick,live,u,v]

def fee (f : Fin n → Bool) := (sites.filter f).length
def active (l : Profile n) (i : Fin n) := l i != free

theorem outer_le (h : Describes e L l) : fee (active l) ≤ fee (live e L) := by
  classical
  have mon (i) (m : active l i = true) : live e L i = true := by
    simp only [live,decide_eq_true_eq]
    intro idle
    cases t : l i with
    | free => simp [active,t] at m
    | src k => exact idle.1 ⟨_,(h.src i k).mp t⟩
    | dst k => exact idle.2 ⟨_,(h.dst i k).mp t⟩
  unfold fee
  induction (sites (n := n)) with
  | nil => exact le_rfl
  | cons i xs ih =>
    by_cases m : active l i = true
    · simpa [m,mon i m] using ih
    cases c : live e L i <;> simp [c,m] <;> omega

include onto p q in
theorem middle_le (d : Nat) :
    (sites.map (weight d a b)).sum ≤ fee (live e U) + fee (live e V) := by
  unfold fee
  induction (sites (n := n)) with
  | nil => exact le_rfl
  | cons i xs ih =>
    have h := weight_le onto p q d i
    cases hu : live e U i <;> cases hv : live e V i <;>
      simp [hu,hv,tick] at h ⊢ <;> omega

theorem fee_le [Fintype W] (inj : Function.Injective e) (L : Layer W) :
    fee (live e L) ≤ 2 * L.cost := by
  classical
  have sub : (sites.filter (live e L)).toFinset.image e ⊆ Width.busy L := by
    intro w hw
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hw
    exact Width.mem_busy.mpr (of_decide_eq_true (List.mem_filter.mp
      (List.mem_toFinset.mp mem)).2)
  have le := Finset.card_le_card sub
  have nd : (sites.filter (live e L)).Nodup := (List.nodup_finRange n).filter _
  rw [Finset.card_image_of_injective _ inj,
    List.toFinset_card_of_nodup nd,Width.busy_card] at le
  exact le

def accepts (d g : Nat) (b : Board n) (l r : Profile n) : Bool :=
  let x := after start l
  let y := after b r
  !meets b l r || !(sites.all (joins d x y)) ||
    decide (2*g ≤ fee (active l) + fee (active r) + (sites.map (weight d x y)).sum)

theorem lower [Fintype W] {d g : Nat} (bij : Function.Bijective e)
    (obs : Local b e L U V R l r z) (h : accepts d g b l r = true) :
    g ≤ L.cost + U.cost + V.cost + R.cost := by
  have meetAll : meets b l r = true := List.all_eq_true.mpr fun i _ =>
    meet (known_covers _) (known_covers _) (obs.front i) (obs.back i)
  have joinAll : sites.all (joins d (after start l) (after b r)) = true :=
    List.all_eq_true.mpr fun i _ => joins_of bij.2 obs.front obs.back _ _
  simp only [accepts,meetAll,joinAll,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
  have x := outer_le obs.left
  have y := outer_le obs.right
  have m := middle_le bij.2 obs.front obs.back d
  have c₁ := fee_le bij.1 L
  have c₂ := fee_le bij.1 U
  have c₃ := fee_le bij.1 V
  have c₄ := fee_le bij.1 R
  omega

theorem cost_bound {N k c g d : Nat} {F : State (Fin n) → State (Fin n)}
    {m h : Fin n → Nat} (model : Table.Model F m h) (cost : Ambient.FourCost F k c)
    (e : Fin N ≃ (Fin n ⊕ Fin k)) (endRows : Board N)
    (seed : ∀ i, pad k (Table.basis (n := n)) (e i) = 2 ^ i.val)
    (last : ∀ i, endRows i = (pad k m (e i),pad k h (e i)))
    {u v : Domains N} {ps : List (Domains N × Domains N)} {opts : Options N}
    (fit : rounds endRows u v initial initial ps = true)
    (check : checkOptions endRows u v opts = true)
    (ok : dispatch u opts (accepts d g endRows) = true) : g ≤ c := by
  obtain ⟨L,U,V,R,act,le⟩ := cost
  obtain ⟨l,r,z,obs⟩ := whole model act e endRows seed last
  exact (lower e.bijective obs (dispatch_of check ok obs (fits_of fit obs))).trans le

end Q1Grover.Borrowed.Tradeoff
