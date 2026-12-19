import Q1Grover.BorrowedTwoSets
import Q1Grover.BorrowedTwoShift

/-! An outer gate leaving the six distinguished wires needs a second
contact in the middle. The middle gate cannot simply move out to the end. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Classical Width.Six
noncomputable section

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}
  {i j t x : W}

def Outside (U A B : Layer W) (t : W) :=
  t ∉ ports A B ∧ t ∉ mandatory U A B

theorem Outside.rev (a : Outside U A B t) (eq : partners U A B = partners V B A) :
    Outside V B A t := by
  unfold Outside mandatory at a ⊢
  rw [← eq]
  simp only [Finset.mem_union,not_or] at a ⊢
  exact ⟨a.2.1,a.1,a.2.2⟩

theorem Outside.free (a : Outside U A B t) : A.Idle t ∧ B.Idle t := by
  have b : t ∉ ports B A := fun h => a.2 (Finset.mem_union_left _ h)
  exact ⟨⟨fun h => a.1 (mem_ports.mpr (.inl h)),fun h => b (mem_ports.mpr (.inr h))⟩,
    ⟨fun h => b (mem_ports.mpr (.inl h)),fun h => a.1 (mem_ports.mpr (.inr h))⟩⟩

theorem Outside.follow (a : Outside U A B i) (f : Form D L U V R A B)
    (g : Link U i j) : Outside U A B j := by
  refine ⟨fun h => a.2 (Finset.mem_union_right _
    (mem_neighbours.mpr ⟨j,h,g.symm⟩)),?_⟩
  intro h
  rcases Finset.mem_union.mp h with p|p
  · exact g.symm.active (front_idle f.rev j p).2
  obtain ⟨q,hq,b⟩ := mem_neighbours.mp p
  exact a.1 ((b.symm.unique g.symm) ▸ hq)

theorem exit_outside (f : Form D L U V R A B) (a : t ∈ exits L U A B) :
    Outside U A B t := by
  obtain ⟨s,b⟩ := Finset.mem_sdiff.mp a
  obtain ⟨_,_,g⟩ := mem_neighbours.mp s
  exact ⟨fun h => g.symm.active (front_idle f t h).1,b⟩

theorem exit_busy (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (a : t ∈ exits L U A B) : t ∈ busy L ∩ (busy U ∪ busy V) :=
  side_set o f (Finset.mem_union_right _ a)

private theorem mandatory_drop (h : x ∈ mandatory U A B) (s : i ∉ ports A B)
    (r : j ∉ ports A B) (g : U.gate i j) : x ∈ mandatory (del U i) A B := by
  rcases Finset.mem_union.mp h with p|p
  · exact Finset.mem_union_left _ p
  obtain ⟨t,b,e⟩ := mem_neighbours.mp p
  refine Finset.mem_union_right _ (mem_neighbours.mpr ⟨t,b,?_⟩)
  rcases e with a|a
  · exact .inl ⟨a,fun eq => s (eq ▸ b)⟩
  exact .inr ⟨a,fun eq => by subst x; exact r ((U.out_eq a g) ▸ b)⟩

private theorem no_move_U (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (h : x ∈ mandatory U A B) (l : Link L x t) (a : Outside U A B i)
    (g : U.gate i j) (e : t = i ∨ t = j)
    (vi : V.Idle i) (vj : V.Idle j) (ri : R.Idle i) (rj : R.Idle j) : False := by
  have b := (a.follow f (.inl g)).free
  obtain ⟨m,k⟩ := shiftUR o f a.free.1 a.free.2 b.1 b.2 g vi vj ri rj
  have u : (del U i).Idle t := e.elim (fun eq => eq.symm ▸ (freed g).1)
    (fun eq => eq.symm ▸ (freed g).2)
  have v : V.Idle t := e.elim (fun eq => eq.symm ▸ vi) (fun eq => eq.symm ▸ vj)
  have h' := mandatory_drop h a.1 (a.follow f (.inl g)).1 g
  exact (Finset.mem_union.mp (mate_busy m k h' l)).elim
    (fun z => mem_busy.mp z u) (fun z => mem_busy.mp z v)

theorem blocked_U (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (a : t ∈ exits L U A B) (g : Link U t j) (vt : V.Idle t)
    (vj : V.Idle j) (rt : R.Idle t) (rj : R.Idle j) : False := by
  obtain ⟨x,h,l⟩ := mem_neighbours.mp (Finset.mem_sdiff.mp a).1
  have out := exit_outside f a
  rcases g with u|u
  · exact no_move_U o f h l out u (.inl rfl) vt vj rt rj
  exact no_move_U o f h l (out.follow f (.inr u)) u (.inr rfl) vj vt rj rt

theorem blocked_V (o : Optimal D L U V R A B) (f : Form D L U V R A B)
    (same : partners U A B = partners V B A)
    (a : t ∈ exits L U A B) (g : Link V t j) (ut : U.Idle t)
    (rt : R.Idle t) (rj : R.Idle j) : False := by
  obtain ⟨x,h,l⟩ := mem_neighbours.mp (Finset.mem_sdiff.mp a).1
  have out := (exit_outside f a).rev same
  have b := (out.follow f.rev g).free
  rcases g with v|v
  · obtain ⟨m,k⟩ := shiftVR o f out.free.2 out.free.1 b.2 b.1 v rt rj
    exact (Finset.mem_union.mp (mate_busy m k h l)).elim
      (fun z => mem_busy.mp z ut) (fun z => mem_busy.mp z (freed v).1)
  obtain ⟨m,k⟩ := shiftVR o f b.2 b.1 out.free.2 out.free.1 v rj rt
  exact (Finset.mem_union.mp (mate_busy m k h l)).elim
    (fun z => mem_busy.mp z ut) (fun z => mem_busy.mp z (freed v).2)

end
end Q1Grover.Borrowed.Two
