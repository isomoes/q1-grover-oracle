import Q1Grover.DirectSum.Block
import Q1Grover.BorrowedPaddingCost

/-! Charge two blocks in one calculation. The total price is strictly
smaller if any gate lies outside both enlarged blocks. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer Ambient Combine Classical
noncomputable section
variable {I J W : Type} {F : State I → State I} {G : State J → State J}
  {e : I → W} {p : J → W} {C D : W → Prop} {L U V R : Layer W}

theorem Core.tensor (cf : Core F) (cg : Core G) : Core (Combine.tensor F G) := by
  rintro (i|j)
  · exact cf.not_fixed (H := Combine.tensor F G) Sum.inl_injective (fun _ => rfl) i
  exact cg.not_fixed (H := Combine.tensor F G) Sum.inr_injective (fun _ => rfl) j

theorem Split.of_pair {H : State W → State W} (dis : ∀ i j, e i ≠ p j)
    (left : ∀ s, H s ∘ e = F (s ∘ e)) (right : ∀ s, H s ∘ p = G (s ∘ p))
    (rest : ∀ s w, w ∉ Set.range e → w ∉ Set.range p → H s w = s w) :
    Split (Set.range e) H := by
  constructor
  · rintro s t same _ ⟨i,rfl⟩
    have eq : s ∘ e = t ∘ e := funext fun j => same _ ⟨j,rfl⟩
    exact congrFun ((left s).trans ((congrArg F eq).trans (left t).symm)) i
  intro s t same w out
  by_cases mem : w ∈ Set.range p
  · obtain ⟨j,rfl⟩ := mem
    have eq : s ∘ p = t ∘ p := funext fun k => same _ (fun ⟨i,h⟩ => dis i k h)
    exact congrFun ((right s).trans ((congrArg G eq).trans (right t).symm)) j
  rw [rest s w out mem,rest t w out mem,same w out]

theorem enlarge_disjoint (dis : ∀ w, C w → D w → False)
    (left : ∀ w, C w → ¬Fixed (run L U V R) w)
    (right : ∀ w, D w → ¬Fixed (run L U V R) w) (red : Reduced U V) :
    ∀ w, enlarge C L U V R w → enlarge D L U V R w → False := by
  rintro w (c|c) (d|d)
  · exact dis w c d
  · exact left w c d.1
  · exact right w d c.1
  exact exclusive red dis c d

variable [Fintype W]

theorem charge_pair (dis : ∀ w, C w → D w → False) (L U V R : Layer W) :
    charge C L U V R + charge D L U V R ≤ total L U V R := by
  have sub (w) (h : D w) : other C w := fun g => dis w g h
  have first (M : Layer W) : (M.filter fun i _ => D i).cost ≤
      (M.filter fun i _ => other C i).cost := by
    apply Finset.card_le_card
    exact fun _ e => mem_edges.mpr ⟨(mem_edges.mp e).1,sub _ (mem_edges.mp e).2⟩
  have last (M : Layer W) : (M.filter fun _ j => D j).cost ≤
      (M.filter fun _ j => other C j).cost := by
    apply Finset.card_le_card
    exact fun _ e => mem_edges.mpr ⟨(mem_edges.mp e).1,sub _ (mem_edges.mp e).2⟩
  rw [← charge_total C L U V R]
  exact Nat.add_le_add le_rfl
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (first L) (last U)) (last V)) (first R))

def waste (C D : W → Prop) (L U V R : Layer W) :=
  total L U V R - (inner C L U V R + inner D L U V R)

def Covered (C D : W → Prop) (M : Layer W) :=
  ∀ ⦃i j⦄, M.gate i j → (C i ∧ C j) ∨ (D i ∧ D j)

private theorem inside_bound (dis : ∀ w, C w → D w → False) (M : Layer W) :
    (M.restrict C).cost + (M.restrict D).cost ≤ M.cost ∧
    ((M.restrict C).cost + (M.restrict D).cost = M.cost → Covered C D M) := by
  let A := (M.restrict C).edges
  let B := (M.restrict D).edges
  have apart : Disjoint A B := Finset.disjoint_left.mpr fun _ l r =>
    dis _ (mem_edges.mp l).2.1 (mem_edges.mp r).2.1
  have sub : A ∪ B ⊆ M.edges := by
    intro x m
    rcases Finset.mem_union.mp m with m|m <;> exact mem_edges.mpr (mem_edges.mp m).1
  have eq : (M.restrict C).cost + (M.restrict D).cost = (A ∪ B).card :=
    (Finset.card_union_of_disjoint apart).symm
  rw [eq]
  refine ⟨Finset.card_le_card sub,fun h i j g => ?_⟩
  have mem : (i,j) ∈ A ∪ B := by
    rw [Finset.eq_of_subset_of_card_le sub h.ge]
    exact mem_edges.mpr g
  rcases Finset.mem_union.mp mem with m|m
  · exact .inl (mem_edges.mp m).2
  exact .inr (mem_edges.mp m).2

theorem no_waste (dis : ∀ w, C w → D w → False) (zero : waste C D L U V R = 0) :
    Covered C D L ∧ Covered C D U ∧ Covered C D V ∧ Covered C D R := by
  have l := inside_bound dis L
  have u := inside_bound dis U
  have v := inside_bound dis V
  have r := inside_bound dis R
  unfold waste total inner at zero
  exact ⟨l.2 (by omega),u.2 (by omega),v.2 (by omega),r.2 (by omega)⟩

variable [Fintype I] [Fintype J]

/-- The sum of the two local gate budgets plus half the discarded gate
count fits the original budget. `C` and `D` need not cover the register. -/
theorem distribute (inj : Function.Injective e) (one : Function.Injective p)
    (eq : ∀ s, run L U V R s ∘ e = F (s ∘ e))
    (act : ∀ s, run L U V R s ∘ p = G (s ∘ p))
    (first : Split (Set.range e) (run L U V R))
    (last : Split (Set.range p) (run L U V R))
    (red : Reduced U V)
    (dis : ∀ w, enlarge (Set.range e) L U V R w →
      enlarge (Set.range p) L U V R w → False) :
    let C := Set.range e
    let D := Set.range p
    ∃ g h, FourCost F (pool C L U V R).card g ∧ FourCost G (pool D L U V R).card h ∧
      2*(g+h) + waste (enlarge C L U V R) (enlarge D L U V R) L U V R ≤ 2*total L U V R := by
  intro C D
  obtain ⟨g,f,m⟩ := restrict_block inj eq first red
  obtain ⟨h,q,n⟩ := restrict_block one act last red
  refine ⟨g,h,f,q,?_⟩
  have := charge_pair dis L U V R
  have := inner_le (enlarge C L U V R) L U V R
  have := inner_le (enlarge D L U V R) L U V R
  unfold waste
  subst C D
  omega

end
end Q1Grover.Borrowed.DirectSum
