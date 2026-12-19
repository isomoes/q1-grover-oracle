import Q1Grover.BorrowedProbeFilter

/-! Once the outer profiles are known, a change at a site uses either
an exterior path (requiring a free outer partner) or an internal gate
(requiring a compatible change at the partner). A bounded number of
applications is sound even when it does not determine both operations. -/

namespace Q1Grover.Borrowed.Probe

open Port

variable {n : Nat} {W : Type} {e : Fin n → W} {L U V R : Layer W}
  {a b z : Board n} {l r : Profile n} {i j k : Fin n} {s t : Port n}

def Uses (e : Fin n → W) (L U : Layer W) (a z : Board n) (j : Fin n) : Port n → Prop
  | free => True
  | src k => Pass e U L j k ∨ (U.gate (e j) (e k) ∧ z k = addF (a k) (a j))
  | dst k => Pass e L U k j ∨ (U.gate (e k) (e j) ∧ z k = addH (a k) (a j))

theorem path_port (h : Path e L U a z j) :
    ∃ s, z j = row a j s ∧ Uses e L U a z j s := by
  rcases h with h|⟨k,⟨h,g⟩|⟨h,g⟩⟩
  · exact ⟨free,h,trivial⟩
  · exact ⟨dst k,h,g⟩
  · exact ⟨src k,h,g⟩

theorem pass_first (h : Describes e L l) (g : Pass e L U i j) : l i = free := by
  obtain ⟨w,out,hit,_⟩ := g
  cases s : l i with
  | free => rfl
  | src k => exact (out ⟨k,L.out_eq ((h.src i k).mp s) hit⟩).elim
  | dst k => exact (L.separate ((h.dst i k).mp s) hit).elim

theorem pass_last (h : Describes e U l) (g : Pass e L U i j) : l j = free := by
  obtain ⟨w,out,_,hit⟩ := g
  cases s : l j with
  | free => rfl
  | src k => exact (U.separate hit ((h.src j k).mp s)).elim
  | dst k => exact (out ⟨k,U.in_eq ((h.dst j k).mp s) hit⟩).elim

def supportedInner (l : Profile n) (a : Board n) (ok : Fin n → Row → Bool)
    (j : Fin n) : Port n → Bool
  | free => true
  | src k => l k == free || (j != k && ok k (addF (a k) (a j)))
  | dst k => l k == free || (j != k && ok k (addH (a k) (a j)))

theorem supportedInner_of {ok : Fin n → Row → Bool} (h : Describes e L l)
    (g : Uses e L U a z j s) (q : ∀ i, ok i (z i) = true) :
    supportedInner l a ok j s = true := by
  cases s with
  | free => rfl
  | src k =>
    rcases g with g|⟨gate,eq⟩
    · simp [supportedInner,pass_last h g]
    have ne : j ≠ k := fun u => Layer.ne gate (congrArg e u)
    simp [supportedInner,ne,← eq,q]
  | dst k =>
    rcases g with g|⟨gate,eq⟩
    · simp [supportedInner,pass_first h g]
    have ne : j ≠ k := fun u => Layer.ne gate (congrArg e u.symm)
    simp [supportedInner,ne,← eq,q]

/-- Follow a potential internal partner to the opposite half. Each step
checks the predicted midpoint row at the other end of the gate. -/
def reach : Nat → Profile n → Profile n → Board n → Board n → Fin n → Row → Bool
  | 0, _, _, a, _, i, v => ports.any fun t => row a i t == v
  | d+1, l, r, a, b, i, v => ports.any fun t =>
    row a i t == v && supportedInner l a (reach d r l b a) i t

theorem reach_of (d : Nat) (hl : Describes e L l) (hr : Describes e R r)
    (p : ∀ i, Path e L U a z i) (q : ∀ i, Path e R V b z i) (i : Fin n) :
    reach d l r a b i (z i) = true := by
  induction d generalizing L U V R l r a b i with
  | zero =>
    obtain ⟨c,eq,_⟩ := path_port (p i)
    exact List.any_eq_true.mpr ⟨c,mem_ports c,beq_iff_eq.mpr eq.symm⟩
  | succ d ih =>
    obtain ⟨c,eq,g⟩ := path_port (p i)
    rw [reach]
    refine List.any_eq_true.mpr ⟨c,mem_ports c,?_⟩
    rw [Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr eq.symm,supportedInner_of hl g (ih hr hl q p)⟩

def okPair (d : Nat) (b : Board n) (l r : Profile n) (j : Fin n) (u v : Port n) : Bool :=
  let x := after start l
  let y := after b r
  row x j u == row y j v && supportedInner l x (reach d r l y x) j u &&
    supportedInner r y (reach d l r x y) j v

theorem local_pair (d : Nat) (obs : Local b e L U V R l r z) (j : Fin n) :
    ∃ u v, okPair d b l r j u v = true ∧
      Uses e L U (after start l) z j u ∧ Uses e R V (after b r) z j v := by
  obtain ⟨u,hu,gu⟩ := path_port (obs.front j)
  obtain ⟨v,hv,gv⟩ := path_port (obs.back j)
  refine ⟨u,v,?_,gu,gv⟩
  rw [okPair,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨beq_iff_eq.mpr (hu.symm.trans hv),
    supportedInner_of obs.left gu (reach_of d obs.right obs.left obs.back obs.front)⟩,
    supportedInner_of obs.right gv (reach_of d obs.left obs.right obs.front obs.back)⟩

def possible (d : Nat) (b : Board n) (l r : Profile n) (j : Fin n) :=
  ports.any fun u => ports.any (okPair d b l r j u)

theorem possible_of (d : Nat) (obs : Local b e L U V R l r z) (j : Fin n) :
    possible d b l r j = true := by
  obtain ⟨u,v,ok,_⟩ := local_pair d obs j
  exact List.any_eq_true.mpr ⟨u,mem_ports _,List.any_eq_true.mpr ⟨v,mem_ports _,ok⟩⟩

def onlyPair (d : Nat) (b : Board n) (l r : Profile n) (j : Fin n) (s t : Port n) : Bool :=
  ports.all fun u => ports.all fun v => !okPair d b l r j u v || (u == s && v == t)

theorem forced_pair {d : Nat} (obs : Local b e L U V R l r z)
    (test : onlyPair d b l r j s t = true) :
    Uses e L U (after start l) z j s ∧ Uses e R V (after b r) z j t := by
  obtain ⟨u,v,ok,gu,gv⟩ := local_pair d obs j
  have result := List.all_eq_true.mp (List.all_eq_true.mp test u (mem_ports u)) v (mem_ports v)
  simp [ok] at result
  obtain ⟨rfl,rfl⟩ := result
  exact ⟨gu,gv⟩

end Q1Grover.Borrowed.Probe
