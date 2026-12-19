import Q1Grover.DirectSum.Project
import Q1Grover.BorrowedAllocation

/-! Both direct matchings can be scheduled in the original two middle
slots. Count the cost of the two projected halves together. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer
variable {W : Type} {D : W → Prop} {L U V R : Layer W}

private theorem turned (a : L.Apart R) (s : State W) :
    (L.join R a).act s = L.act (R.act s) := by
  rw [join_act]
  exact commute (fun _ _ _ u v => (a v).1.2 ⟨_,u⟩)
    (fun _ _ _ u v => (a u).2.1 ⟨_,v⟩) _

private theorem merge {A B : Layer W} (a : L.Apart A)
    (b : L.Apart B) (c : A.Apart B) : (L.join A a).Apart B := by
  intro i j v
  have both {w : W} (x : L.Idle w) (y : A.Idle w) : (L.join A a).Idle w := by
    constructor
    · rintro ⟨k,t|t⟩
      · exact x.1 ⟨_,t⟩
      exact y.1 ⟨_,t⟩
    rintro ⟨k,t|t⟩
    · exact x.2 ⟨_,t⟩
    exact y.2 ⟨_,t⟩
  exact ⟨both (b v).1 (c v).1,both (b v).2 (c v).2⟩

theorem divide [Fintype W] (M : Layer W) (P : W → W → Prop) :
    (M.filter P).cost + (M.filter fun i j => ¬P i j).cost = M.cost := by
  classical
  have eq (Q : W → W → Prop) :
      (M.filter Q).edges = M.edges.filter (fun e => Q e.1 e.2) := by
    ext e
    simp only [mem_edges,Finset.mem_filter]
    rfl
  unfold cost
  rw [eq,eq]
  convert Finset.card_filter_add_card_filter_not (s := M.edges)
    (fun e : W × W => P e.1 e.2) using 1
  congr 3

namespace Side
private theorem fits (h : Side D L U V R) (t : Side D R V U L) :
    ((U.restrict D).join h.stay h.fit).Apart t.shift := by
  apply merge h.fit t.free
  have ok := t.apart h
  intro i j g
  have sub {i} (z : h.direct.Idle i) : h.stay.Idle i :=
    ⟨fun ⟨_,f⟩ => z.1 ⟨_,f.1⟩,fun ⟨_,f⟩ => z.2 ⟨_,f.1⟩⟩
  exact ⟨sub (ok g).1,sub (ok g).2⟩

def slot (h : Side D L U V R) (t : Side D R V U L) :=
  ((U.restrict D).join h.stay h.fit).join t.shift (fits h t)

theorem slot_only (h : Side D L U V R) (t : Side D R V U L) : Only D (slot h t) :=
  ((restrict_only D U).join (h.only.filter _)).join (t.only.filter _)

private theorem break_up (h : Side D L U V R) (s : State W) :
    h.direct.act s = h.stay.act (h.shift.act s) ∧
    h.direct.act s = h.shift.act (h.stay.act s) := by
  have first := split_act h.direct (fun i _ => (U.restrict D).Source i) s
  refine ⟨first,first.trans ?_⟩
  exact commute (L := h.shift) (R := h.stay) (fun _ _ _ x y => h.direct.separate x.1 y.1)
    (fun _ _ _ x y => h.direct.separate x.1 y.1) _

/-- Only the direct gates trade places. No such gate has to commute
through a retained internal gate. -/
theorem schedule (h : Side D L U V R) (t : Side D R V U L) (s : State W) :
    (V.restrict D).act (t.direct.act (h.direct.act ((U.restrict D).act s))) =
      (slot t h).act ((slot h t).act s) := by
  have swap (x : State W) : t.shift.act (h.shift.act x) = h.shift.act (t.shift.act x) :=
    commute (L := h.shift) (R := t.shift)
      (fun _ _ _ u v => disjoint_roles (h := h) (t := t) u.1 v.1)
      (fun _ _ _ u v => disjoint_roles (h := t) (t := h) u.1 v.1) _
  unfold slot
  rw [(h.break_up _).2,(t.break_up _).1,swap,turned (fits t h),turned t.fit,
    join_act (fits h t),join_act h.fit]

theorem realizes (h : Side D L U V R) (t : Side D R V U L)
    (ind : Independent D (run L U V R)) (s : State W) :
    Agree D (run L U V R s)
      (run (L.restrict D) (slot h t) (slot t h) (R.restrict D) s) := by
  have eq := project h t ind s
  rw [schedule] at eq
  exact eq

theorem price [Fintype W] (h : Side D L U V R) (t : Side D R V U L) :
    (slot h t).cost + (slot t h).cost =
      (U.restrict D).cost + (V.restrict D).cost + h.direct.cost + t.direct.cost := by
  have a : h.shift.cost + h.stay.cost = h.direct.cost := divide _ _
  have b : t.shift.cost + t.stay.cost = t.direct.cost := divide _ _
  unfold slot
  rw [cost_join,cost_join,cost_join,cost_join]
  omega

end Side
end Q1Grover.Borrowed.DirectSum
