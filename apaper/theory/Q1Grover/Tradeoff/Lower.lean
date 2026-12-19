import Q1Grover.Tradeoff.Replace
import Q1Grover.Tradeoff.Tight.Extract
import Q1Grover.Tradeoff.Support.Small

/-! If the narrower register admits a four-layer solution, the ordinary
first-step bound can be improved by at least two endpoints. -/
namespace Q1Grover.Borrowed.Tradeoff
open Ambient Width Layer DirectSum Classical
noncomputable section

variable {n g : Nat} {F : State (Fin n) → State (Fin n)}
  {W : Type} [Fintype W] {D K : W → Prop} {L U V R A B : Layer W}
  {x y p q a b : W}

private theorem support_eq (f : Form D L U V R A B)
    (frame : Tight.Frame L U V R x y p q a b)
    (ports : ∀ ⦃i j⦄, A.gate i j ∨ B.gate i j → (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (active : ∀ w, D w → ¬Fixed (full L U V R A B) w) :
    busy R ∪ (busy L ∪ (busy U ∪ busy V)) = Finset.univ.filter D := by
  ext w
  have incl {M : Layer W} (h : Only D M) (m : w ∈ busy M) : D w := by
    by_contra bad
    exact mem_busy.mp m ⟨fun ⟨_,t⟩ => bad (h t).1,fun ⟨_,t⟩ => bad (h t).2⟩
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  simp only [Finset.mem_union]
  constructor
  · rintro (t|t|t|t)
    · exact incl f.r t
    · exact incl f.l t
    · exact incl f.u t
    exact incl f.v t
  intro dw
  by_contra bad
  simp only [mem_busy, not_or, not_not] at bad
  obtain ⟨r,l,u,v⟩ := bad
  have wx : w ≠ x := by rintro rfl; exact frame.xp.active u
  have wy : w ≠ y := by rintro rfl; exact frame.qy.symm.active v
  have off {M : Layer W} (h : ∀ ⦃i j⦄, M.gate i j → A.gate i j ∨ B.gate i j) : M.Idle w := by
    constructor
    · rintro ⟨j,g⟩
      exact (ports (h g)).elim (fun e => wx e.1) (fun e => wy e.1)
    rintro ⟨i,g⟩
    exact (ports (h g)).elim (fun e => wy e.2) (fun e => wx e.2)
  have ia : A.Idle w := off fun _ _ g => .inl g
  have ib : B.Idle w := off fun _ _ g => .inr g
  apply active w dw
  constructor
  · intro s
    rw [full,run,keep r.2,keep v.2,keep ib.2,keep ia.2,keep u.2,keep l.2]
  rw [full,run,pulse_fixed l.1,pulse_fixed u.1,pulse_fixed ia.1,pulse_fixed ib.1,
    pulse_fixed v.1,pulse_fixed r.1]

omit [Fintype W] in
private theorem close (h : ∀ ⦃i j⦄, L.gate i j → (K i ↔ K j)) :
    Two.ClosedPart.ClosedOn K L := by
  rintro i j hi (g|g)
  · exact (h g).mp hi
  exact (h g).mpr hi

private theorem unused (l : Only D L) (u : Only D U) (v : Only D V) (r : Only D R) :
    (usedBorrowed D L U V R).card ≤ 0 := by
  refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_))
  intro w m
  obtain ⟨_,out,hit⟩ := Finset.mem_filter.mp m
  have idle {M : Layer W} (h : Only D M) : M.Idle w :=
    ⟨fun ⟨_,g⟩ => out (h g).1,fun ⟨_,g⟩ => out (h g).2⟩
  exact hit ⟨idle l,idle u,idle v,idle r⟩

theorem Step.first_lower (h : Step F 1 g) : n + 20 ≤ 2*g := by
  by_contra low
  obtain ⟨L,U,V,R,A,B,f,_,cap,act,x,y,p,q,a,b,frame,ports⟩ := Tight.extract h
  have active : ∀ w, data w → ¬Fixed (full L U V R A B) w := by
    rw [act]
    exact data_active (h.core (by omega))
  have cover := support_eq f frame ports active
  have size := congrArg Finset.card cover
  rw [← dataCount,count_data] at size
  obtain ⟨C,sz,cx,cy,sub,closed,paid⟩ := frame.small (by omega)
  rw [cover] at sub
  let K := fun i => i ∈ C
  have only : ∀ ⦃i j⦄, A.gate i j ∨ B.gate i j → K i ∧ K j := by
    intro i j edge
    rcases ports edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨cx,cy⟩
    exact ⟨cy,cx⟩
  have p0 : DataFour data (full L U V R A B) := by
    rw [act]
    exact data_only h.2.1 1
  obtain ⟨P,Q,S,J,l,u,v,r,eq,le⟩ := replace_small (K := K) f p0 active
    (fun _ t => (Finset.mem_filter.mp (sub t)).2) (by simpa [dataCount,K] using sz)
    (fun _ _ t => only (.inl t)) (fun _ _ t => only (.inr t))
    (close fun _ _ t => closed (.inl t)) (close fun _ _ t => closed (.inr (.inl t)))
    (close fun _ _ t => closed (.inr (.inr (.inl t))))
    (close fun _ _ t => closed (.inr (.inr (.inr t)))) paid
  obtain ⟨rest,_,on,_⟩ := contract (fun s => congrFun (eq.trans act) s)
  exact h.2.2.2 (pack_cost Sum.inl_injective (fun _ => Iff.rfl) rest on
    (le.trans cap) (unused l u v r))

theorem Gap.lower (h : Gap F g) : 8 ≤ n ∧ n + 20 ≤ 2*g := by
  refine ⟨small h,?_⟩
  obtain ⟨k,p⟩ := gap_iff.mp h
  by_cases one : k = 1
  · exact (one ▸ p : Step F 1 g).first_lower
  have t := necessary p
  unfold overhead at t
  split_ifs at t <;> omega

theorem Gap.eight {F : State (Fin 8) → State (Fin 8)} (h : Gap F g) :
    Step F 1 g ∧ (g = 14 ∨ g = 15) := by
  have t := Tradeoff.eight h
  have := h.lower
  exact ⟨t.1,by omega⟩

end
end Q1Grover.Borrowed.Tradeoff
