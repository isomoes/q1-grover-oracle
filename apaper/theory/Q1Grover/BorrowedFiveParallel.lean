import Q1Grover.BorrowedFiveRigid
import Q1Grover.BorrowedBlocks

/-! The cost of copies of the five-wire example at the four-layer
deadline. A gate shared between copies must not be counted twice. -/
namespace Q1Grover.Borrowed.Copies
open Cut (Index)

variable {k b : Nat} {L U V R : Layer (Wires k b)}

theorem full (h : ∀ s, run L U V R s = goal s) (i : Fin k) :
    ∃ a, Profile5.Full (block i) L U V R a := by
  apply Profile5.rigid (block_inj i)
  · intro s; rw [h]; rfl
  intro t ht; rw [h]
  exact supported i t ht

private def triple (a b c : Index) (j : Fin 3) : Index :=
  Probe.entry 0 [a,b,c] j.val

open Classical in
private theorem occupied (P : Wires k b → Prop) (x y z : Index)
    (inj : ∀ i j, triple x y z i = triple x y z j → i = j)
    (h : ∀ i, P (block i x) ∧ P (block i y) ∧ P (block i z)) :
    3 * k ≤ (Finset.univ.filter P).card := by
  let e := fun t : Fin k × Fin 3 => block (b := b) t.1 (triple x y z t.2)
  have one : Function.Injective e := by
    intro u v eq
    obtain ⟨a,c⟩ := data_copies eq
    exact Prod.ext a (inj _ _ c)
  have sub : Finset.univ.image e ⊆ Finset.univ.filter P := by
    intro w hw
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    fin_cases j
    · exact (h i).1
    · exact (h i).2.1
    · exact (h i).2.2
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ one] at count
  simpa [Nat.mul_comm] using count

/-- In layers 1,3 count controls in the data blocks, in 2,4 count targets.
These are lower bounds even with arbitrary gates between distinct blocks. -/
theorem layer_lower (h : ∀ s, run L U V R s = goal s) :
    3*k ≤ L.cost ∧ 3*k ≤ U.cost ∧ 3*k ≤ V.cost ∧ 3*k ≤ R.cost := by
  rw [← L.source_card,← U.target_card,← V.source_card,← R.target_card]
  refine ⟨occupied _ 1 3 0 (by decide) ?_,occupied _ 3 4 1 (by decide) ?_,
    occupied _ 2 4 0 (by decide) ?_,occupied _ 0 4 1 (by decide) ?_⟩
  · intro i
    obtain ⟨a,t⟩ := full h i
    exact ⟨⟨_,t.left.1⟩,⟨_,t.left.2.1⟩,⟨a,t.left.2.2⟩⟩
  · intro i
    obtain ⟨a,t⟩ := full h i
    exact ⟨⟨_,t.front.1⟩,⟨_,t.front.2.1⟩,⟨a,t.front.2.2⟩⟩
  · intro i
    obtain ⟨a,t⟩ := full h i
    exact ⟨⟨_,t.back.1⟩,⟨_,t.back.2.1⟩,⟨a,t.back.2.2⟩⟩
  intro i
  obtain ⟨a,t⟩ := full h i
  exact ⟨⟨_,t.right.1⟩,⟨_,t.right.2.1⟩,⟨a,t.right.2.2⟩⟩

theorem cost_lower (h : ∀ s, run L U V R s = goal s) :
    12*k ≤ L.cost + U.cost + V.cost + R.cost := by
  obtain ⟨_,_,_,_⟩ := layer_lower h
  omega

theorem optimal_cost (h : k ≤ b) :
    (∃ L U V R : Layer (Wires k b), (∀ s, run L U V R s = goal s) ∧
      L.cost + U.cost + V.cost + R.cost = 12*k) ∧
    ∀ L U V R : Layer (Wires k b), (∀ s, run L U V R s = goal s) →
      12*k ≤ L.cost + U.cost + V.cost + R.cost := by
  obtain ⟨L,U,V,R,eq,le⟩ := four_le h
  exact ⟨⟨L,U,V,R,eq,Nat.le_antisymm le (cost_lower eq)⟩,fun _ _ _ _ => cost_lower⟩

end Q1Grover.Borrowed.Copies
