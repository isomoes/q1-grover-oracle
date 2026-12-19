import Q1Grover.Tradeoff.Active
import Q1Grover.BorrowedTwoClosedBase

/-! A small closed part of a normal form can be replaced using a
projection of a different, possibly much more expensive, data-only
solution. No assumptions on the intermediate gates of that solution. -/
namespace Q1Grover.Borrowed.Tradeoff
open Ambient Layer Width DirectSum Two.ClosedPart Classical
noncomputable section
variable {W : Type} {D K : W → Prop} {H : State W → State W}
  {L U V R A B X Y Z T : Layer W}

/-- In the absence of fixed data positions, a pure four-layer solution
projects to a pure solution on any independent component. -/
theorem project_plain (plain : DataFour D H) (active : ∀ i, D i → ¬Fixed H i)
    (sep : Split K H) :
    ∃ P Q S J : Layer W, Only K P ∧ Only K Q ∧ Only K S ∧ Only K J ∧
      ∀ s, Agree K (H s) (run P Q S J s) := by
  obtain ⟨P,Q,S,J,p,_,_,_,eq⟩ := plain
  have trimEq := (trim P Q S J).trans eq
  have red := diff_reduced Q S
  have left : Split K (run P (Q.diff S) (S.diff Q) J) := trimEq.symm ▸ sep
  have unchanged : enlarge K P (Q.diff S) (S.diff Q) J = K := by
    funext a
    apply propext
    refine ⟨?_, Or.inl⟩
    rintro (m|m)
    · exact m
    obtain ⟨_,_,f|f⟩ := (m.touches red).1
    · exact (active a (p f).2 (trimEq ▸ m.1)).elim
    exact (active a (p f).1 (trimEq ▸ m.1)).elim
  have both := sides (C := K) (L := P) (R := J) (by rw [unchanged]; exact left) red
  rw [unchanged] at both
  obtain ⟨u,v⟩ := both
  refine ⟨_,_,_,_,restrict_only K P,u.slot_only v,v.slot_only u,restrict_only K J,?_⟩
  rw [← trimEq]
  exact u.realizes v left.left

private theorem out_run (x : Outside D K X) (y : Outside D K Y)
    (z : Outside D K Z) (t : Outside D K T) (s) :
    Agree K (run X Y Z T s) s := by
  intro i hi
  rw [run,keep (t.idle hi).2,keep (z.idle hi).2,keep (y.idle hi).2,keep (x.idle hi).2]

private theorem in_full (f : Form K L U V R A B) (s) :
    Agree (other K) (full L U V R A B s) s := by
  intro i hi
  rw [full,run,f.r.outside hi,f.v.outside hi,f.b.outside hi,f.a.outside hi,
    f.u.outside hi,f.l.outside hi]

private theorem sep_full (f : Form K L U V R A B) (x : Outside D K X) (y : Outside D K Y)
    (z : Outside D K Z) (t : Outside D K T)
    (eq : ∀ s, H s = run X Y Z T (full L U V R A B s)) : Split K H := by
  constructor
  · intro i j same u hu
    rw [eq,eq,out_run x y z t _ _ hu,out_run x y z t _ _ hu]
    exact f.r.agree (f.v.agree (f.b.agree (f.a.agree (f.u.agree (f.l.agree same))))) _ hu
  intro i j same
  have sub : Agree (other K) (full L U V R A B i) (full L U V R A B j) := by
    intro w hw
    rw [in_full f _ _ hw,in_full f _ _ hw,same _ hw]
  rw [eq,eq]
  exact t.2.agree (z.2.agree (y.2.agree (x.2.agree sub)))

variable [Fintype W]

private theorem three (small : dataCount K ≤ 7) (h : Only K L) : L.cost ≤ 3 := by
  have sub : busy L ⊆ Finset.univ.filter K := by
    intro i m
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra hi
    exact mem_busy.mp m ⟨fun ⟨_,f⟩ => hi (h f).1,fun ⟨_,f⟩ => hi (h f).2⟩
  have le : (busy L).card ≤ dataCount K := Finset.card_le_card sub
  rw [busy_card] at le
  omega

theorem replace_small (f : Form D L U V R A B)
    (plain : DataFour D (full L U V R A B))
    (active : ∀ i, D i → ¬Fixed (full L U V R A B) i)
    (sub : ∀ i, K i → D i) (small : dataCount K ≤ 7)
    (a : Only K A) (b : Only K B)
    (cl : ClosedOn K L) (cu : ClosedOn K U) (cv : ClosedOn K V) (cr : ClosedOn K R)
    (cost : 8 ≤ DirectSum.inner K L U V R) :
    ∃ P Q S J : Layer W, Only D P ∧ Only D Q ∧ Only D S ∧ Only D J ∧
      run P Q S J = full L U V R A B ∧ total P Q S J ≤ total L U V R + 4 := by
  have insideForm := inside f a b
  obtain ⟨X,x,el⟩ := Two.ClosedPart.split cl f.l
  obtain ⟨Y,y,eu⟩ := Two.ClosedPart.split cu f.u
  obtain ⟨Z,z,ev⟩ := Two.ClosedPart.split cv f.v
  obtain ⟨T,t,er⟩ := Two.ClosedPart.split cr f.r
  let G := full (L.restrict K) (U.restrict K) (V.restrict K) (R.restrict K) A B
  have eq (s) : full L U V R A B s = run X Y Z T (G s) := by
    rw [el,eu,ev,er,extendAction insideForm x y z t]
  obtain ⟨P,Q,S,J,p,q,u,j,agree⟩ :=
    project_plain plain active (sep_full insideForm x y z t eq)
  have alt := Six.zero_form p q u j
  have same (s) : G s = full P Q S J empty empty s := by
    funext i
    by_cases hi : K i
    · have v := agree s i hi
      rw [eq,out_run x y z t _ _ hi] at v
      simpa only [full,run,empty_act] using v
    exact (in_full insideForm s i hi).trans (in_full alt s i hi).symm
  refine ⟨_,_,_,_,x.sum sub p,y.sum sub q,z.sum sub u,t.sum sub j,?_,?_⟩
  · funext s
    rw [eq,same,← extendAction alt x y z t]
    simp only [full,run,empty_act]
  have := three small p
  have := three small q
  have := three small u
  have := three small j
  unfold total
  rw [el,eu,ev,er]
  simp only [cost_join]
  unfold DirectSum.inner at cost
  omega

end
end Q1Grover.Borrowed.Tradeoff
