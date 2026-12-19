import Q1Grover.BorrowedGateBoundMoves
import Q1Grover.BorrowedExactUpper

/-! The sharp four-layer width bound can be met without increasing CNOT count. -/
namespace Q1Grover.Borrowed
open Width Layer Combine Classical

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}

namespace GateBound
noncomputable section

private def ports (A B : Layer W) :=
  (Finset.univ.filter A.Source) ∪ (Finset.univ.filter B.Target)

private theorem mem {i : W} : i ∈ ports A B ↔ A.Source i ∨ B.Target i := by simp [ports]

private theorem count (h : ∀ ⦃i j k⦄, B.gate i j → A.gate j k → False) :
    (ports A B).card = A.cost + B.cost := by
  have dis : Disjoint (Finset.univ.filter A.Source) (Finset.univ.filter B.Target) := by
    apply Finset.disjoint_left.mpr
    intro i x y
    obtain ⟨_,_,a⟩ := Finset.mem_filter.mp x
    obtain ⟨_,_,b⟩ := Finset.mem_filter.mp y
    exact h b a
  rw [ports,Finset.card_union_of_disjoint dis,source_card,target_card]

private theorem busy {i : W} : i ∈ ports L L ↔ ¬L.Idle i := by
  rw [mem,Idle]; tauto

/-- Each relay occupies two distinct endpoints in L: its U-idle endpoint
and the U partner of its other endpoint. -/
theorem Tight.outer (m : Tight D L U V R A B) (f : Form D L U V R A B) :
    A.cost + B.cost ≤ L.cost := by
  let P := ports U U ∩ ports L L
  have ex (i : ports A B) : ∃ p : P, U.gate i.val p.val ∨ U.gate p.val i.val := by
    rcases mem.mp i.property with ⟨_,a⟩|⟨_,b⟩
    · obtain ⟨p,u⟩ := Minimal.occupiedA m.minimal f a
      exact ⟨⟨p,Finset.mem_inter.mpr ⟨mem.mpr (.inr ⟨_,u⟩),
        busy.mpr (m.partnerA f a u)⟩⟩,.inl u⟩
    obtain ⟨p,u⟩ := Minimal.occupiedB m.minimal f b
    exact ⟨⟨p,Finset.mem_inter.mpr ⟨mem.mpr (.inl ⟨_,u⟩),
      busy.mpr (m.partnerB f b u)⟩⟩,.inr u⟩
  obtain ⟨p,h⟩ := axiomOfChoice ex
  have le : (ports A B).card ≤ P.card := by
    apply Finset.card_le_card_of_injective (f := p)
    intro i j eq
    have u := h i
    rw [eq] at u
    apply Subtype.ext
    rcases u with a|a <;> rcases h j with b|b
    · exact U.in_eq a b
    · exact (U.separate a b).elim
    · exact (U.separate b a).elim
    · exact U.out_eq a b
  have dis : Disjoint (ports B A) P := by
    apply Finset.disjoint_left.mpr
    intro i x y
    apply busy.mp (Finset.mem_inter.mp y).1
    rcases mem.mp x with ⟨_,b⟩|⟨_,a⟩
    · exact (f.front.right b).1
    exact (f.front.left a).2
  have sub : ports B A ∪ P ⊆ ports L L := by
    intro i h
    rcases Finset.mem_union.mp h with x|y
    · apply busy.mpr
      rcases mem.mp x with ⟨_,b⟩|⟨_,a⟩
      · exact m.leftB f b
      exact m.leftA f a
    exact (Finset.mem_inter.mp y).2
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,count f.ab,count (fun _ _ _ => L.separate)] at bound
  rw [count f.ba] at le
  omega

theorem capacity (D : W → Prop) (L U V R : Layer W) :
    L.cost + U.cost + V.cost + R.cost ≤
      2 * (dataCount D + (usedBorrowed D L U V R).card) := by
  have layer (M : Layer W) (idle : ∀ w, L.Idle w ∧ U.Idle w ∧ V.Idle w ∧ R.Idle w → M.Idle w) :
      M.cost + M.cost ≤ dataCount D + (usedBorrowed D L U V R).card := by
    have sub : ports M M ⊆ Finset.univ.filter D ∪ usedBorrowed D L U V R := by
      intro w h
      apply Finset.mem_union.mpr
      by_cases d : D w
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
      exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,fun x => busy.mp h (idle w x)⟩)
    rw [← count (fun _ _ _ => M.separate)]
    exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have l := layer L (fun _ h => h.1)
  have u := layer U (fun _ h => h.2.1)
  have v := layer V (fun _ h => h.2.2.1)
  have r := layer R (fun _ h => h.2.2.2)
  omega

/-- Fixing the six-layer gate sum makes every removed relay save three
physical gates. In the minimizing form all four direct layers cost at least k. -/
private theorem compress (e : Expansion D L U V R A B) :
    ∃ X Y Z T, run X Y Z T = run e.first e.second e.third e.fourth ∧
      (usedBorrowed D X Y Z T).card ≤ A.cost + B.cost ∧
      8 * (usedBorrowed D X Y Z T).card ≤ X.cost + Y.cost + Z.cost + T.cost ∧
      X.cost + Y.cost + Z.cost + T.cost ≤
        e.first.cost + e.second.cost + e.third.cost + e.fourth.cost := by
  let ok := fun k => ∃ X Y Z T P Q, Form D X Y Z T P Q ∧
    full X Y Z T P Q = full L U V R A B ∧
    X.cost + Y.cost + Z.cost + T.cost + P.cost + Q.cost =
      L.cost + U.cost + V.cost + R.cost + A.cost + B.cost ∧ P.cost + Q.cost = k
  have start : ok (A.cost + B.cost) := ⟨_,_,_,_,_,_,ofExpansion e,rfl,rfl,rfl⟩
  have ex : ∃ k, ok k := ⟨_,start⟩
  obtain ⟨X,Y,Z,T,P,Q,h,act,c,w⟩ := Nat.find_spec ex
  have m : Tight D X Y Z T P Q := by
    intro _ _ _ _ _ _ a eq cost
    exact w.trans_le (Nat.find_min' ex ⟨_,_,_,_,_,_,a,eq.symm.trans act,cost.symm.trans c,rfl⟩)
  have le := w.trans_le (Nat.find_min' ex start)
  let p := h.allocate (le.trans e.capacity)
  refine ⟨p.first,p.second,p.third,p.fourth,
    (funext p.correct).trans (act.trans (funext e.correct).symm),p.width.trans_le le,?_,?_⟩
  · rw [p.width,p.gate_count]
    have l := m.outer h
    have u := Minimal.charge m.minimal h
    have v := Minimal.charge (Tight.minimal m.rev) h.rev
    have r := Tight.outer m.rev h.rev
    omega
  rw [p.gate_count,e.gate_count]
  omega

end
end GateBound

/-- Each necessary wire charges at least eight gates to the input.
Both the data width and the gate budget can bound the resulting width. -/
theorem four_gate_profile (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ X Y Z T : Layer W, run X Y Z T = run L U V R ∧
      (usedBorrowed D X Y Z T).card ≤ min (worst (dataCount D)) (relayCount D L U V R) ∧
      8 * (usedBorrowed D X Y Z T).card ≤ L.cost + U.cost + V.cost + R.cost ∧
      X.cost + Y.cost + Z.cost + T.cost ≤ L.cost + U.cost + V.cost + R.cost := by
  obtain ⟨A,B,e,eq,n,_,cost⟩ := Expansion.reexpand_cost f g
  obtain ⟨X,Y,Z,T,act,le,lower,upper⟩ := GateBound.compress e
  have rel := le.trans_eq n
  by_cases ok : (usedBorrowed D X Y Z T).card ≤ worst (dataCount D)
  · exact ⟨X,Y,Z,T,act.trans eq,le_min ok rel,lower.trans (upper.trans cost),upper.trans cost⟩
  -- If k exceeds the threshold, a narrower realization uses at most 4k wires.
  obtain ⟨P,Q,S,H,same,w⟩ := kStar_attained D L U V R
  have bound := w.trans_le (kStar_upper f g)
  have narrow := bound.trans (Nat.le_of_not_ge ok)
  refine ⟨P,Q,S,H,same,le_min bound (narrow.trans rel),by omega,?_⟩
  have room : dataCount D + (usedBorrowed D P Q S H).card ≤
      4 * (usedBorrowed D X Y Z T).card := by
    unfold worst at bound ok
    split at bound <;> split at ok <;> omega
  have := GateBound.capacity D P Q S H
  omega

/-- Simultaneously meet the sharp universal width, the original relay
budget, and the original CNOT budget, on the same ambient wires. -/
theorem four_gate_bound_min (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ X Y Z T : Layer W, run X Y Z T = run L U V R ∧
      (usedBorrowed D X Y Z T).card ≤ min (worst (dataCount D)) (relayCount D L U V R) ∧
      X.cost + Y.cost + Z.cost + T.cost ≤ L.cost + U.cost + V.cost + R.cost := by
  obtain ⟨X,Y,Z,T,eq,w,_,c⟩ := four_gate_profile f g
  exact ⟨X,Y,Z,T,eq,w,c⟩

theorem four_gate_bound (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ X Y Z T : Layer W, run X Y Z T = run L U V R ∧
      (usedBorrowed D X Y Z T).card ≤ worst (dataCount D) ∧
      X.cost + Y.cost + Z.cost + T.cost ≤ L.cost + U.cost + V.cost + R.cost := by
  obtain ⟨X,Y,Z,T,eq,w,c⟩ := four_gate_bound_min f g
  exact ⟨X,Y,Z,T,eq,w.trans (min_le_left _ _),c⟩

end Q1Grover.Borrowed
