import Q1Grover.BorrowedOptimal

/-! Moving one data gate across idle slots without changing the relay layers. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Width.Six

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W} {i j : W}

private theorem shiftOptimal {Y Z T : Layer W} (o : Optimal D L U V R A B)
    (eq : full L U V R A B = full L Y Z T A B)
    (cost : U.cost + V.cost + R.cost = Y.cost + Z.cost + T.cost) :
    Optimal D L Y Z T A B := by
  intro X' Y' Z' T' P Q f a c
  exact o f (eq.trans a) (by omega)

omit [Fintype W] in
private theorem shiftDrop (i : W) (s : Slot U A B) : Slot (del U i) A B :=
  ⟨fun _ _ a => ⟨fun ⟨_,g⟩ => (s.left a).1 ⟨_,g.1⟩,One.dropIdle i (s.left a).2⟩,
   fun _ _ b => ⟨One.dropIdle i (s.right b).1,fun ⟨_,g⟩ => (s.right b).2 ⟨_,g.1⟩⟩⟩

omit [Fintype W] in
private theorem shiftCancel (n : i ≠ j) (vi : V.Idle i) (vj : V.Idle j) :
    del (V.join (single i j n) (space _ vi vj)) i = V := by
  have eq : (del (V.join (single i j n) (space _ vi vj)) i).gate = V.gate := by
    funext x y
    apply propext
    constructor
    · rintro ⟨g|g,h⟩
      · exact g
      exact (h g.1).elim
    intro g
    exact ⟨.inl g,fun e => vi.1 ⟨_,e ▸ g⟩⟩
  generalize del _ i = M at eq ⊢
  cases M
  cases V
  simp_all

variable (o : Optimal D L U V R A B) (f : Form D L U V R A B)
  (ai : A.Idle i) (bi : B.Idle i) (aj : A.Idle j) (bj : B.Idle j)
include o f ai bi aj bj

theorem shiftVR (g : V.gate i j) (ri : R.Idle i) (rj : R.Idle j) :
    Optimal D L U (del V i) (R.join (single i j (ne g)) (space _ ri rj)) A B ∧
    Form D L U (del V i) (R.join (single i j (ne g)) (space _ ri rj)) A B := by
  constructor
  · apply shiftOptimal o
    · funext s
      unfold full run
      rw [join_act,apartAct (space (ne g) ri rj),peel g]
    rw [addCost,delCost g]
    omega
  refine { f with
    v := f.v.filter _
    r := f.r.join (oneOnly _ (f.v g))
    back := shiftDrop i f.back
    outerA := ?_
    outerB := ?_ }
  · intro x y a
    exact ⟨(f.outerA a).1,One.joinIdle (f.outerA a).2
      ((One.atom (ne g)).idle (fun e => ai.2 ⟨_,e ▸ a⟩) (fun e => aj.2 ⟨_,e ▸ a⟩))⟩
  intro x y b
  exact ⟨One.joinIdle (f.outerB b).1
    ((One.atom (ne g)).idle (fun e => bi.1 ⟨_,e ▸ b⟩) (fun e => bj.1 ⟨_,e ▸ b⟩)),
    (f.outerB b).2⟩

theorem shiftUV (g : U.gate i j) (vi : V.Idle i) (vj : V.Idle j) :
    Optimal D L (del U i) (V.join (single i j (ne g)) (space _ vi vj)) R A B ∧
    Form D L (del U i) (V.join (single i j (ne g)) (space _ vi vj)) R A B := by
  constructor
  · apply shiftOptimal o
    · funext s
      unfold full run
      rw [join_act,apartAct (space (ne g) vi vj),apartAct (space (ne g) bi bj),
        apartAct (space (ne g) ai aj),peel g]
    rw [addCost,delCost g]
    omega
  exact { f with
    u := f.u.filter _
    v := f.v.join (oneOnly _ (f.u g))
    front := shiftDrop i f.front
    back := f.back.add (space (ne g) vi vj) bi.2 bj ai aj.1 }

theorem shiftUR (g : U.gate i j) (vi : V.Idle i) (vj : V.Idle j)
    (ri : R.Idle i) (rj : R.Idle j) :
    Optimal D L (del U i) V (R.join (single i j (ne g)) (space _ ri rj)) A B ∧
    Form D L (del U i) V (R.join (single i j (ne g)) (space _ ri rj)) A B := by
  obtain ⟨o',f'⟩ := shiftUV o f ai bi aj bj g vi vj
  have gate : (V.join (single i j (ne g)) (space _ vi vj)).gate i j := .inr ⟨rfl,rfl⟩
  have h := shiftVR o' f' ai bi aj bj gate ri rj
  rw [shiftCancel (ne g) vi vj] at h
  exact h

end Q1Grover.Borrowed.Two
