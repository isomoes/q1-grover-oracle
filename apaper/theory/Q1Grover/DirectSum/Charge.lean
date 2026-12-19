import Q1Grover.DirectSum.Schedule

/-! The outside slots pay at the control, the middle slots at the
target. Each replacement receives two units from distinct crossed gates.
Each old gate is charged on just one side of the partition. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer Classical
noncomputable section
variable {W : Type} [Fintype W] {D : W → Prop} {L U V R : Layer W}

def other (D : W → Prop) (i : W) := ¬D i

def inner (D : W → Prop) (L U V R : Layer W) :=
  (L.restrict D).cost + (U.restrict D).cost + (V.restrict D).cost + (R.restrict D).cost

def total (L U V R : Layer W) := L.cost + U.cost + V.cost + R.cost

def charge (D : W → Prop) (L U V R : Layer W) :=
  (L.filter fun i _ => D i).cost + (U.filter fun _ j => D j).cost +
  (V.filter fun _ j => D j).cost + (R.filter fun i _ => D i).cost

theorem charge_total (D : W → Prop) (L U V R : Layer W) :
    charge D L U V R + charge (other D) L U V R = total L U V R := by
  have := divide L (fun i _ => D i)
  have := divide U (fun _ j => D j)
  have := divide V (fun _ j => D j)
  have := divide R (fun i _ => D i)
  unfold charge total other
  omega

theorem inner_le (D : W → Prop) (L U V R : Layer W) :
    inner D L U V R ≤ charge D L U V R := by
  have left (M : Layer W) : (M.restrict D).cost ≤ (M.filter fun i _ => D i).cost := by
    apply Finset.card_le_card
    exact fun _ e => mem_edges.mpr ⟨(mem_edges.mp e).1,(mem_edges.mp e).2.1⟩
  have right (M : Layer W) : (M.restrict D).cost ≤ (M.filter fun _ j => D j).cost := by
    apply Finset.card_le_card
    exact fun _ e => mem_edges.mpr ⟨(mem_edges.mp e).1,(mem_edges.mp e).2.2⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (left L) (right U)) (right V)) (left R)

namespace Side
variable (h : Side D L U V R) (t : Side D R V U L)

private theorem control (h : Side D L U V R) :
    (L.restrict D).cost + h.direct.cost ≤ (L.filter fun i _ => D i).cost := by
  let M := L.filter fun i _ => D i
  have eq := divide M (fun _ j => D j)
  have same : (M.filter fun _ j => D j).edges = (L.restrict D).edges := by
    ext e
    simp [M,restrict,Layer.filter,and_assoc]
  have le : h.direct.cost ≤ (M.filter fun _ j => ¬D j).cost := by
    rw [← source_card,← source_card]
    apply Finset.card_le_card
    intro i mem
    obtain ⟨j,a,di,ha,_,f,_⟩ := (Finset.mem_filter.mp mem).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,⟨f,di⟩,ha⟩
  unfold cost at eq
  rw [same] at eq
  exact (Nat.add_le_add_left le _).trans_eq eq

private theorem target (h : Side D L U V R) :
    (U.restrict D).cost + h.direct.cost ≤ (U.filter fun _ j => D j).cost := by
  let M := U.filter fun _ j => D j
  have eq := divide M (fun i _ => D i)
  have same : (M.filter fun i _ => D i).edges = (U.restrict D).edges := by
    ext e
    simp [M,restrict,Layer.filter,and_assoc,and_comm]
  have le : h.direct.cost ≤ (M.filter fun i _ => ¬D i).cost := by
    rw [← target_card,← target_card]
    apply Finset.card_le_card
    intro i mem
    obtain ⟨j,a,_,ha,di,_,g⟩ := (Finset.mem_filter.mp mem).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,⟨g,di⟩,ha⟩
  unfold cost at eq
  rw [same] at eq
  exact (Nat.add_le_add_left le _).trans_eq eq

def cost (h : Side D L U V R) (t : Side D R V U L) :=
  total (L.restrict D) (slot h t) (slot t h) (R.restrict D)

theorem bound (h : Side D L U V R) (t : Side D R V U L) :
    2 * cost h t ≤ charge D L U V R + inner D L U V R := by
  have := h.control
  have := h.target
  have := t.control
  have := t.target
  have := price h t
  unfold cost total charge inner
  omega

end Side

def crossings (D : W → Prop) (L U V R : Layer W) :=
  total L U V R - (inner D L U V R + inner (other D) L U V R)

/-- The bound is strict as soon as any crossed gate survives trimming. -/
theorem saved (a : Side D L U V R) (b : Side D R V U L)
    (c : Side (other D) L U V R) (d : Side (other D) R V U L) :
    2 * (a.cost b + c.cost d) + crossings D L U V R ≤ 2 * total L U V R := by
  have := a.bound b
  have := c.bound d
  have := inner_le D L U V R
  have := inner_le (other D) L U V R
  have := charge_total D L U V R
  unfold crossings
  omega

end
end Q1Grover.Borrowed.DirectSum
