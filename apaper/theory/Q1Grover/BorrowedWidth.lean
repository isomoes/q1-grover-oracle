import Q1Grover.BorrowedWidthMoves
import Q1Grover.BorrowedAllocation
import Mathlib.Data.Nat.Find

/-! Width compression for four parallel CNOT layers. The minimum is taken
at fixed outer layers, middle action and unexpanded middle gate count. -/
namespace Q1Grover.Borrowed.Width

open Layer Classical
noncomputable section

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}

def dataCount (D : W → Prop) := (Finset.univ.filter D).card

theorem Minimal.apart (m : Minimal D L U V R A B) (f : Form D L U V R A B) :
    A.Apart B := by
  intro k q b
  exact ⟨⟨fun ⟨_,a⟩ => m.noSrc f a b,fun ⟨_,a⟩ => f.ab a b⟩,
    ⟨fun ⟨_,a⟩ => f.ba b a,fun ⟨_,a⟩ => m.noDst f a b⟩⟩

/-- Charge the A sources and B targets to disjoint subsets of U. -/
theorem Minimal.charge (m : Minimal D L U V R A B) (f : Form D L U V R A B) :
    A.cost + B.cost ≤ U.cost := by
  let X := U.filter fun i _ => A.Source i
  let Y := U.filter fun _ j => B.Target j
  have ax : A.cost ≤ X.cost := by
    rw [← source_card,← source_card]
    apply Finset.card_le_card
    intro i h
    obtain ⟨d,j,a⟩ := Finset.mem_filter.mp h
    obtain ⟨q,u⟩ := m.occupiedA f a
    exact Finset.mem_filter.mpr ⟨d,q,u,j,a⟩
  have by' : B.cost ≤ Y.cost := by
    rw [← target_card,← target_card]
    apply Finset.card_le_card
    intro q h
    obtain ⟨d,k,b⟩ := Finset.mem_filter.mp h
    obtain ⟨i,u⟩ := m.occupiedB f b
    exact Finset.mem_filter.mpr ⟨d,i,u,k,b⟩
  have dis : Disjoint X.edges Y.edges := by
    apply Finset.disjoint_left.mpr
    intro e x y
    obtain ⟨u,_,a⟩ := mem_edges.mp x
    obtain ⟨_,_,b⟩ := mem_edges.mp y
    exact m.noBridge f a b u
  apply (Nat.add_le_add ax by').trans
  unfold cost
  rw [← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro e h
  rcases Finset.mem_union.mp h with x|y
  · exact mem_edges.mpr (mem_edges.mp x).1
  · exact mem_edges.mpr (mem_edges.mp y).1

private theorem endpoints (h : Only D U) :
    U.cost + U.cost + (Finset.univ.filter fun i => D i ∧ U.Idle i).card ≤ dataCount D := by
  let S := Finset.univ.filter U.Source
  let T := Finset.univ.filter U.Target
  let I := Finset.univ.filter fun i => D i ∧ U.Idle i
  have st : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i s t
    obtain ⟨_,g⟩ := (Finset.mem_filter.mp s).2
    exact not_target g (Finset.mem_filter.mp t).2
  have dis : Disjoint (S ∪ T) I := by
    apply Finset.disjoint_left.mpr
    intro i a b
    have z := (Finset.mem_filter.mp b).2.2
    rcases Finset.mem_union.mp a with s|t
    · exact z.1 (Finset.mem_filter.mp s).2
    · exact z.2 (Finset.mem_filter.mp t).2
  rw [show U.cost + U.cost = S.card + T.card from
      congrArg₂ Nat.add (source_card U).symm (target_card U).symm,
    ← Finset.card_union_of_disjoint st,← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro i e
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases Finset.mem_union.mp e with a|b
  · rcases Finset.mem_union.mp a with s|t
    · obtain ⟨_,g⟩ := (Finset.mem_filter.mp s).2
      exact (h g).1
    · obtain ⟨_,g⟩ := (Finset.mem_filter.mp t).2
      exact (h g).2
  · exact (Finset.mem_filter.mp b).2.1

theorem Minimal.bound (m : Minimal D L U V R A B) (f : Form D L U V R A B) :
    3 * (A.cost + B.cost) ≤ dataCount D := by
  have dis : Disjoint (Finset.univ.filter A.Target) (Finset.univ.filter B.Source) := by
    apply Finset.disjoint_left.mpr
    intro i t s
    obtain ⟨_,a⟩ := (Finset.mem_filter.mp t).2
    obtain ⟨_,b⟩ := (Finset.mem_filter.mp s).2
    exact f.ab a b
  have idle : A.cost + B.cost ≤ (Finset.univ.filter fun i => D i ∧ U.Idle i).card := by
    rw [← target_card A,← source_card B,← Finset.card_union_of_disjoint dis]
    apply Finset.card_le_card
    intro i h
    rcases Finset.mem_union.mp h with t|s
    · obtain ⟨d,_,a⟩ := Finset.mem_filter.mp t
      exact Finset.mem_filter.mpr ⟨d,(f.a a).2,(f.front.left a).2⟩
    · obtain ⟨d,_,b⟩ := Finset.mem_filter.mp s
      exact Finset.mem_filter.mpr ⟨d,(f.b b).1,(f.front.right b).1⟩
  have := endpoints f.u
  have := m.charge f
  omega

/-- Pure data theorem: outer layers are unchanged and direct cost is
preserved exactly. Thus reducing the relay count saves three gates per relay. -/
theorem compress (f : Form D L U V R A B) :
    ∃ X Y P Q, Form D L X Y R P Q ∧ run U A B V = run X P Q Y ∧
      U.cost + V.cost + A.cost + B.cost = X.cost + Y.cost + P.cost + Q.cost ∧
      P.cost + Q.cost ≤ A.cost + B.cost ∧ P.Apart Q ∧
      3 * (P.cost + Q.cost) ≤ dataCount D := by
  let eligible := fun n => ∃ X Y P Q, Form D L X Y R P Q ∧ run U A B V = run X P Q Y ∧
    U.cost + V.cost + A.cost + B.cost = X.cost + Y.cost + P.cost + Q.cost ∧
    P.cost + Q.cost = n
  have start : eligible (A.cost + B.cost) := ⟨_,_,_,_,f,rfl,rfl,rfl⟩
  have ex : ∃ n, eligible n := ⟨_,start⟩
  obtain ⟨X,Y,P,Q,g,e,c,w⟩ := Nat.find_spec ex
  have m : Minimal D L X Y R P Q := by
    intro S T H K h eq cost
    rw [w]
    exact Nat.find_min' ex ⟨_,_,_,_,h,e.trans eq,c.trans cost,rfl⟩
  exact ⟨X,Y,P,Q,g,e,c,w.trans_le (Nat.find_min' ex start),m.apart g,m.bound g⟩

def Form.allocate (f : Form D L U V R A B) (cap : A.cost + B.cost ≤ borrowedCount D) :
    Expansion D L U V R A B :=
  Expansion.allocate f.l f.u f.v f.r f.a f.b
    (fun _ _ a => ⟨⟨(f.outerA a).1,(f.back.right a).1,(f.front.left a).1⟩,
      (f.front.left a).2,(f.outerA a).2,(f.back.right a).2⟩)
    (fun _ _ b => ⟨⟨(f.outerB b).1,(f.front.right b).1,(f.back.left b).1⟩,
      (f.back.left b).2,(f.outerB b).2,(f.front.right b).2⟩)
    (fun _ ⟨_,a⟩ ⟨_,b⟩ => f.ba b a) (fun _ ⟨_,b⟩ ⟨_,a⟩ => f.ab a b) cap

theorem compressExpansion (e : Expansion D L U V R A B) :
    ∃ X Y P Q, ∃ p : Expansion D L X Y R P Q,
      run p.first p.second p.third p.fourth = run e.first e.second e.third e.fourth ∧
      P.cost + Q.cost ≤ A.cost + B.cost ∧ 3 * (P.cost + Q.cost) ≤ dataCount D ∧
      p.first.cost + p.second.cost + p.third.cost + p.fourth.cost + 3 * (A.cost + B.cost) =
        e.first.cost + e.second.cost + e.third.cost + e.fourth.cost + 3 * (P.cost + Q.cost) := by
  obtain ⟨X,Y,P,Q,g,eq,c,w,_,b⟩ := compress (ofExpansion e)
  let p := g.allocate (w.trans e.capacity)
  refine ⟨X,Y,P,Q,p,?_,w,b,?_⟩
  · funext s
    rw [p.correct,e.correct]
    exact congrArg R.act (congrFun eq.symm (L.act s))
  · rw [p.gate_count,e.gate_count]
    omega

/-- Actual borrowed wires touched, on the original ambient wire type. -/
theorem four_width (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ X Y Z T : Layer W, run X Y Z T = run L U V R ∧
      (usedBorrowed D X Y Z T).card ≤ min (borrowedCount D) (dataCount D / 3) ∧
      (usedBorrowed D X Y Z T).card ≤ relayCount D L U V R ∧
      X.cost + Y.cost + Z.cost + T.cost ≤ L.cost + U.cost + V.cost + R.cost := by
  obtain ⟨A,B,e,eq,n,_,c⟩ := Expansion.reexpand_cost f g
  obtain ⟨_,_,_,_,p,h,w,b,t⟩ := compressExpansion e
  refine ⟨_,_,_,_,h.trans eq,?_,?_,?_⟩
  · rw [p.width]
    exact le_min p.capacity (by omega)
  · rw [p.width]
    exact w.trans_eq n
  · omega

/-- In the five-layer implementation the new middle matching has at most
one gate per three data wires; the cost saving still uses the original count. -/
theorem five_width (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ X Y Z : Layer W, Only D X ∧ Only D Y ∧ Only D Z ∧
      Y.cost ≤ min (relayCount D L U V R) (dataCount D / 3) ∧
      (L.restrict D).cost + X.cost + Y.cost + Z.cost + (R.restrict D).cost +
        3 * relayCount D L U V R ≤ L.cost + U.cost + V.cost + R.cost ∧
      ∀ s, run L U V R s = (R.restrict D).act
        (Z.act (Y.act (X.act ((L.restrict D).act s)))) := by
  obtain ⟨A,B,e,eq,n,_,c⟩ := Expansion.reexpand_cost f g
  obtain ⟨X,Z,P,Q,h,m,cost,w,a,b⟩ := compress (ofExpansion e)
  refine ⟨X,P.join Q a,Z,h.u,h.a.join h.b,h.v,?_,?_,?_⟩
  · rw [cost_join]
    omega
  · rw [cost_join]
    rw [e.gate_count] at c
    omega
  · intro s
    rw [← eq,e.correct,join_act]
    exact congrArg (R.restrict D).act (congrFun m ((L.restrict D).act s))

end
end Q1Grover.Borrowed.Width
