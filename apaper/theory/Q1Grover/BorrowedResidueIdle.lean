import Q1Grover.BorrowedWidth

/-! A data wire idle in all six matchings can replace one borrowed relay. -/

namespace Q1Grover.Borrowed.Width

open Layer Classical

variable {W : Type} {D E : W → Prop} {L A B : Layer W}

/-- Enlarging the data set during allocation cannot activate an old outside
wire as a data endpoint: these endpoints belong to the original matchings. -/
theorem idle_mixed (p : Relay E A) (q : Relay E B) (c : p.Compatible q)
    (h : L.Apart (p.mixed q c)) (l : Only D L) (a : Only D A) (b : Only D B)
    {w : W} (out : ¬D w) (inside : E w) : (L.join (p.mixed q c) h).Idle w := by
  constructor
  · rintro ⟨_,g|g|g⟩
    · exact out (l g).1
    · obtain ⟨_,f⟩ := (p.put_source w).mp ⟨_,g⟩
      exact out (a f).1
    · exact (q.dst g).1 inside
  · rintro ⟨_,g|g|g⟩
    · exact out (l g).2
    · exact (p.src g).2 inside
    · obtain ⟨_,f⟩ := (q.send_target w).mp ⟨_,g⟩
      exact out (b f).2

private theorem room [Fintype W] (S : Finset W) (h : ∀ w ∈ S, ¬E w) :
    S.card ≤ borrowedCount E :=
  Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w hw⟩

/-- Reserve the idle data wire and all but one of the original relay
wires for a fresh expansion. Correctness holds for arbitrary initial bits. -/
theorem idle_reduce_cost {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W} {t : W}
    (f : Form D L U V R A B) (ht : D t)
    (idle : L.Idle t ∧ U.Idle t ∧ V.Idle t ∧ R.Idle t ∧ A.Idle t ∧ B.Idle t)
    (pos : 0 < A.cost + B.cost) (cap : A.cost + B.cost ≤ borrowedCount D) :
    ∃ L' U' V' R' : Layer W, (∀ s, run L' U' V' R' s = R.act (run U A B V (L.act s))) ∧
      (usedBorrowed D L' U' V' R').card < A.cost + B.cost ∧
      L'.cost + U'.cost + V'.cost + R'.cost =
        L.cost + U.cost + V.cost + R.cost + 4*(A.cost + B.cost) := by
  let old := f.allocate cap
  let S := usedBorrowed D old.first old.second old.third old.fourth
  have size : S.card = A.cost + B.cost := old.width
  have outside {w} (hw : w ∈ S) : ¬D w := (Finset.mem_filter.mp hw).2.1
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (pos.trans_eq size.symm)
  let T := S.erase a
  have small : T.card = A.cost + B.cost - 1 := (Finset.card_erase_of_mem ha).trans
    (congrArg (· - 1) size)
  have dis {w} (hw : D w) : w ∉ T := fun m => outside (Finset.mem_erase.mp m).2 hw
  let E := fun w => w ∉ insert t T
  have enough : A.cost + B.cost ≤ borrowedCount E := by
    refine le_trans ?_ (room (insert t T) fun _ hw h => h hw)
    rw [Finset.card_insert_of_notMem (dis ht), small]
    omega
  have lift {M : Layer W} (m : Only D M) (free : M.Idle t) : Only E M := by
    intro i j g
    have hi : i ≠ t := fun eq => free.1 (eq ▸ (show M.Source i from ⟨_,g⟩))
    have hj : j ≠ t := fun eq => free.2 (eq ▸ (show M.Target j from ⟨_,g⟩))
    simp [E, hi, hj, dis (m g).1, dis (m g).2]
  obtain ⟨il,iu,iv,ir,ia,ib⟩ := idle
  have fresh : Form E L U V R A B :=
    ⟨lift f.l il, lift f.u iu, lift f.v iv, lift f.r ir, lift f.a ia, lift f.b ib,
      f.ab, f.ba, f.outerA, f.outerB, f.front, f.back⟩
  let p := fresh.allocate enough
  refine ⟨p.first,p.second,p.third,p.fourth,p.correct,?_,p.gate_count⟩
  have sub : usedBorrowed D p.first p.second p.third p.fourth ⊆ T := by
    intro w hw
    obtain ⟨_,out,active⟩ := Finset.mem_filter.mp hw
    by_contra miss
    have inside : E w := by
      simp [E, miss, show w ≠ t from fun eq => out (eq ▸ ht)]
    exact active ⟨idle_mixed p.a p.b p.c _ f.l f.a f.b out inside,
      idle_mixed p.b p.a p.c.rev _ f.u f.b f.a out inside,
      idle_mixed p.a p.b p.c _ f.v f.a f.b out inside,
      idle_mixed p.b p.a p.c.rev _ f.r f.b f.a out inside⟩
  exact (Finset.card_le_card sub).trans_lt (by omega)

theorem idle_reduce {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W} {t : W}
    (f : Form D L U V R A B) (ht : D t)
    (idle : L.Idle t ∧ U.Idle t ∧ V.Idle t ∧ R.Idle t ∧ A.Idle t ∧ B.Idle t)
    (pos : 0 < A.cost + B.cost) (cap : A.cost + B.cost ≤ borrowedCount D) :
    ∃ L' U' V' R' : Layer W, (∀ s, run L' U' V' R' s = R.act (run U A B V (L.act s))) ∧
      (usedBorrowed D L' U' V' R').card < A.cost + B.cost := by
  obtain ⟨P,Q,S,T,act,width,_⟩ := idle_reduce_cost f ht idle pos cap
  exact ⟨P,Q,S,T,act,width⟩

end Q1Grover.Borrowed.Width
