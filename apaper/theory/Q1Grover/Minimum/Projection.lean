import Q1Grover.Minimum.Check

/-! Projection of two actual layers onto a data block. A nonreciprocal
reference consumes an exterior port in the first layer. In particular the
same port cannot send to a wire that receives again in the second layer. -/
namespace Q1Grover.Borrowed.Minimum

open Probe Port
open Cut (Mask push push_keep push_hit)
variable {n : Nat} {W : Type} {e : Fin n → W} {L U : Layer W}
  {x : Board n} {l p : Profile n} {i j k : Fin n} {a b : Mask W}

/-- A path starting at k and ending at j in the primal or the dual. -/
def Via (e : Fin n → W) (L U : Layer W) (k j : Fin n) :=
  Pass e L U k j ∨ Pass e U L j k

theorem Via.dual (h : Via e L U k j) : Via e L.dual U.dual k j := by
  rcases h with ⟨w,out,g,f⟩ | ⟨w,out,f,g⟩
  · exact .inr ⟨w,out,f,g⟩
  exact .inl ⟨w,out,g,f⟩

theorem Via.unique (inj : Function.Injective e) (h : Via e L U k i) (t : Via e L U k j) :
    i = j := by
  rcases h with ⟨u,_,a,b⟩ | ⟨u,_,b,a⟩ <;> rcases t with ⟨v,_,c,d⟩ | ⟨v,_,d,c⟩
  · cases L.out_eq a c
    exact inj (U.out_eq b d)
  · exact (L.separate c a).elim
  · exact (L.separate a c).elim
  cases L.in_eq a c
  exact inj (U.in_eq b d)

theorem Via.free_at (h : Via e L U k j) (d : Describes e L l) : l k = free :=
  h.elim (pass_first d) (pass_last d)

theorem forced_path (h : Uses e L U x (after x p) j (p j))
    (f : forced x p j k = true) : Via e L U k j := by
  unfold forced at f
  cases u : p j with
  | free => simp [u,forcedAt] at f
  | src t =>
    rw [u] at h f
    simp only [forcedAt,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at f
    obtain ⟨rfl,ne⟩ := f
    exact .inr (Or.resolve_right h fun g => ne g.2)
  | dst t =>
    rw [u] at h f
    simp only [forcedAt,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at f
    obtain ⟨rfl,ne⟩ := f
    exact .inl (Or.resolve_right h fun g => ne g.2)

def Allowed (x : Board n) (l p : Profile n) :=
  ∀ i k, l k = free ∨ forced x p i k = false

private theorem injective_paths (inj : Function.Injective e)
    (paths : ∀ j k, forced x p j k = true → Via e L U k j) : distinct x p = true := by
  refine List.all_eq_true.mpr fun k _ => List.all_eq_true.mpr fun i _ => ?_
  by_cases hi : forced x p i k = true
  · rw [Bool.or_eq_true]
    refine .inr (List.all_eq_true.mpr fun j _ => ?_)
    by_cases hj : forced x p j k = true
    · rw [Bool.or_eq_true]
      exact .inl (beq_iff_eq.mpr ((paths i k hi).unique inj (paths j k hj)))
    simp [hj]
  simp [hi]

/-- A mask formed by two successive receptions on an exterior site
requires the first sender to be free of forced two-gate paths. -/
private theorem unspent (free_out : ∀ i w, ¬inside e w → L.gate (e i) w → l i = free)
    (paths : ∀ j k, forced x p j k = true → Via e L U k j)
    {v w : W} (out : ¬inside e w) (g : L.gate (e i) w) (t : U.gate v w) :
    spare x l p i = true := by
  rw [spare,Bool.and_eq_true]
  refine ⟨beq_iff_eq.mpr (free_out i w out g),List.all_eq_true.mpr fun j _ => ?_⟩
  suffices ¬ forced x p j i = true by simp [this]
  intro h
  rcases paths j i h with ⟨u,_,f,s⟩ | ⟨u,_,_,f⟩
  · cases L.out_eq f g
    exact U.separate t s
  exact L.separate f g

theorem accepts_zero (x : Board n) (l p : Profile n) (get : Row → Nat) :
    accepts x l p get 0 = true := by simp [accepts]

private theorem accepts_any (ha : ZeroOutside e a)
    (free_out : ∀ i w, ¬inside e w → L.gate (e i) w → l i = free)
    (paths : ∀ j k, forced x p j k = true → Via e L U k j)
    (get : Row → Nat)
    (one : ∀ i, push L a (e i) = get (x i))
    (two : ∀ i, push U (push L a) (e i) = get (after x p i)) (w : W) :
    accepts x l p get (push U (push L a) w) = true := by
  have first (v : W) (nz : push L a v ≠ 0) : ∃ i, push L a v = get (x i) := by
    by_cases hv : inside e v
    · obtain ⟨i,rfl⟩ := hv
      exact ⟨i,one i⟩
    obtain ⟨i,_,eq⟩ := sender ha hv nz
    exact ⟨i,eq.trans (one i)⟩
  have single (v : W) : accepts x l p get (push L a v) = true := by
    by_cases hz : push L a v = 0
    · rw [hz]; exact accepts_zero _ _ _ _
    obtain ⟨i,eq⟩ := first v hz
    rw [accepts,Bool.or_eq_true]
    refine .inr (List.any_eq_true.mpr ⟨i,List.mem_finRange _,?_⟩)
    simp [eq]
  by_cases hw : inside e w
  · obtain ⟨i,rfl⟩ := hw
    rw [accepts,Bool.or_eq_true]
    refine .inr (List.any_eq_true.mpr ⟨i,List.mem_finRange _,?_⟩)
    simp [two]
  by_cases ht : U.Target w
  case neg =>
    rw [push_keep ht]
    exact single w
  obtain ⟨v,t⟩ := ht
  rw [push_hit t]
  by_cases hz : push L a w = 0
  · rw [hz,Nat.zero_xor]; exact single v
  by_cases hv : push L a v = 0
  · rw [hv,Nat.xor_zero]; exact single w
  obtain ⟨i,g,eq⟩ := sender ha hw hz
  obtain ⟨j,ej⟩ := first v hv
  rw [accepts,Bool.or_eq_true]
  refine .inr (List.any_eq_true.mpr ⟨i,List.mem_finRange _,?_⟩)
  rw [Bool.or_eq_true,Bool.and_eq_true]
  refine .inr ⟨unspent free_out paths hw g t,List.any_eq_true.mpr ⟨j,List.mem_finRange _,?_⟩⟩
  rw [eq,one,ej]
  simp

/-- A half-circuit certificate including support for the masks on
*all* wires, with no enumeration of wires outside the specified block. -/
structure Half (e : Fin n → W) (L : Layer W) (x : Board n) (l p : Profile n)
    (a b : Mask W) : Prop where
  desc : Describes e L l
  valid : Allowed x l p
  unique : distinct x p = true
  cut : after x p = view e a b
  primal : ∀ w, accepts x l p Prod.fst (a w) = true
  dual : ∀ w, accepts x l p Prod.snd (b w) = true

theorem project (inj : Function.Injective e) (L U : Layer W)
    (ha : ZeroOutside e a) (hb : ZeroOutside e b) :
    ∃ l p, Half e L (after (view e a b) l) l p
      (push U (push L a)) (push U.dual (push L.dual b)) := by
  obtain ⟨l,d⟩ := describe inj L
  let x := view e (push L a) (push L.dual b)
  let z := view e (push U (push L a)) (push U.dual (push L.dual b))
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice fun j => path_port (path_two L U ha hb j)
  have cut : after x p = z := funext fun j => (hp j).1.symm
  have paths (j k) (f : forced x p j k = true) : Via e L U k j := by
    apply forced_path _ f
    rw [cut]
    exact (hp j).2
  refine ⟨l,p,?_⟩
  rw [d.rows ha hb]
  refine ⟨d,fun j k => ?_,injective_paths inj paths,cut,?_,?_⟩
  · exact or_iff_not_imp_left.mpr fun used =>
      Bool.eq_false_iff.mpr fun f => used ((paths j k f).free_at d)
  · apply accepts_any ha _ paths Prod.fst (fun _ => rfl) (by intro i; rw [cut]; rfl)
    intro i w out g
    cases h : l i with
    | free => rfl
    | src k => exact (out ⟨k,L.out_eq ((d.src i k).mp h) g⟩).elim
    | dst k => exact (L.separate ((d.dst i k).mp h) g).elim
  apply accepts_any (L := L.dual) (U := U.dual) hb _ (fun j k f => (paths j k f).dual)
    Prod.snd (fun _ => rfl) (by intro i; rw [cut]; rfl)
  intro i w out g
  cases h : l i with
  | free => rfl
  | src k => exact (L.separate g ((d.src i k).mp h)).elim
  | dst k => exact (out ⟨k,L.in_eq ((d.dst i k).mp h) g⟩).elim

end Q1Grover.Borrowed.Minimum
