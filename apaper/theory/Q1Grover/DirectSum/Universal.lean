import Q1Grover.DirectSum.Block
import Q1Grover.BorrowedSpectrumBase

/-! For a finite action without independent identity coordinates, a lower
bound with arbitrary outside wires follows from the ordinary threshold.
The environment in `Combine.Hard` need not even be a finite type. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer Ambient Combine Classical
noncomputable section
variable {I W : Type} {F : State I → State I} {e : I → W}
  {L U V R : Layer W} {k : Nat}

private theorem neighbor {w i j : W} (a : L.gate w i ∨ L.gate i w)
    (b : L.gate w j ∨ L.gate j w) : i = j := by
  rcases a with f|f <;> rcases b with g|g
  · exact L.out_eq f g
  · exact (L.separate g f).elim
  · exact (L.separate f g).elim
  exact L.in_eq f g

theorem finite_pool [Fintype I] (e : I → W) (L R : Layer W) (red : Reduced U V) :
    ∃ A : Finset W, ∀ a, a ∈ A ↔ Assigned (Set.range e) L U V R a := by
  let near (i : I) (w : W) := L.gate (e i) w ∨ L.gate w (e i)
  let f (i : I) := if h : ∃ w, near i w then h.choose else e i
  refine ⟨(Finset.univ.image f).filter (Assigned (Set.range e) L U V R),fun a => ?_⟩
  rw [Finset.mem_filter,and_iff_right_of_imp]
  intro p
  obtain ⟨_,⟨i,rfl⟩,g⟩ := (p.touches red).1
  have hit : ∃ w, near i w := ⟨a,g⟩
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by
    simp only [f,dif_pos hit]
    exact neighbor hit.choose_spec g⟩

private def pull {J : Type} {p : J → W} (inj : Function.Injective p) (M : Layer W) :
    Layer J where
  gate i j := M.gate (p i) (p j)
  out_eq f g := inj (M.out_eq f g)
  in_eq f g := inj (M.in_eq f g)
  separate f g := M.separate f g

private theorem pulled {J : Type} {p : J → W} (inj : Function.Injective p)
    {D : W → Prop} (cover : ∀ w, D w → ∃ i, p i = w)
    {M : Layer W} (only : Only D M) (s : State W) :
    M.act s ∘ p = (pull inj M).act (s ∘ p) := by
  funext j
  rw [Function.comp_apply]
  by_cases t : M.Target (p j)
  · obtain ⟨w,g⟩ := t
    obtain ⟨i,rfl⟩ := cover w (only g).1
    rw [hit g,hit (show (pull inj M).gate i j from g)]
    rfl
  rw [keep t,keep (show ¬(pull inj M).Target j from fun ⟨_,g⟩ => t ⟨_,g⟩)]
  rfl

/-- No cost accounting and no finiteness assumption on `W`. -/
theorem restrict_width (inj : Function.Injective e)
    (eq : ∀ s, run L U V R s ∘ e = F (s ∘ e))
    (split : Split (Set.range e) (run L U V R)) (red : Reduced U V)
    (A : Finset W) (all : ∀ w, w ∈ A ↔ Assigned (Set.range e) L U V R w) :
    Four F A.card := by
  let a : Fin A.card → W := fun i => (A.equivFin.symm i).val
  have ha (i) := (all (a i)).mp (A.equivFin.symm i).property
  have out (i) : a i ∉ Set.range e := by
    obtain ⟨_,_,_,p|p⟩ := ha i <;> exact p.2.1
  let p := Sum.elim e a
  have one : Function.Injective p := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (inj h)
    · exact (out j ⟨i,h⟩).elim
    · exact (out i ⟨j,h.symm⟩).elim
    exact congrArg Sum.inr (A.equivFin.symm.injective (Subtype.ext h))
  let D := enlarge (Set.range e) L U V R
  have cover : ∀ w, D w → ∃ i, p i = w := by
    rintro w (⟨i,rfl⟩|h)
    · exact ⟨.inl i,rfl⟩
    let j : A := ⟨w,(all _).mpr h⟩
    exact ⟨.inr (A.equivFin j),congrArg Subtype.val (A.equivFin.symm_apply_apply j)⟩
  have ex := split.grow A all
  obtain ⟨u,v⟩ := sides ex red
  refine ⟨pull one (L.restrict D),pull one (u.slot v),pull one (v.slot u),
    pull one (R.restrict D),fun s => ?_⟩
  let t := Function.extend p s (fun _ => false)
  have ext : t ∘ p = s := funext (one.extend_apply s (fun _ => false))
  have same := u.realizes v ex.left t
  have cut : run (L.restrict D) (u.slot v) (v.slot u) (R.restrict D) t ∘ p =
      run (pull one (L.restrict D)) (pull one (u.slot v)) (pull one (v.slot u))
        (pull one (R.restrict D)) s := by
    rw [run,pulled one cover (restrict_only D R),pulled one cover (v.slot_only u),
      pulled one cover (u.slot_only v),pulled one cover (restrict_only D L),ext]
    rfl
  rw [← cut,← ext]
  funext w
  cases w with
  | inl i => exact (same (e i) (.inl ⟨i,rfl⟩)).symm.trans (congrFun (eq t) i)
  | inr j => exact (same (a j) (.inr (ha j))).symm.trans ((ha j).1.1 t)

variable [Fintype I]

/-- Every ordinary local width lower bound forces as many distinct
fixed outside coordinates, each adjacent to the block in the first slot. -/
theorem force (need : ∀ b, Four F b → k ≤ b) (inj : Function.Injective e)
    (eq : ∀ s, run L U V R s ∘ e = F (s ∘ e))
    (pres : ∀ t, Clean (Set.range e) t → Clean (Set.range e) (run L U V R t)) :
    ∃ a : Fin k → W, Function.Injective a ∧ ∀ j,
      a j ∉ Set.range e ∧ Touch (Set.range e) L (a j) ∧
      Fixed (run L U V R) (a j) := by
  let P := U.diff V
  let Q := V.diff U
  have red : Reduced P Q := diff_reduced _ _
  have same : run L P Q R = run L U V R := trim _ _ _ _
  obtain ⟨A,all⟩ := finite_pool e L R red
  have le := need _ (restrict_width (F := F) inj (by rw [same]; exact eq)
    (by rw [same]; exact split_of_action eq pres) red A all)
  let f (j : Fin k) := A.equivFin.symm (Fin.castLE le j)
  refine ⟨fun j => (f j).val,?_,fun j => ?_⟩
  · intro i j h
    exact Fin.ext (congrArg (@Fin.val A.card) (A.equivFin.symm.injective (Subtype.ext h)))
  have p := (all _).mp (f j).property
  refine ⟨?_,(p.touches red).1,by rw [← same]; exact p.1⟩
  obtain ⟨_,_,_,h|h⟩ := p <;> exact h.2.1

/-- The stronger combinable certificate used by the width proof is now
equivalent to an ordinary threshold together with the core condition. -/
theorem hard_iff : Hard F k ↔ Core F ∧ ∀ b, Four F b ↔ k ≤ b := by
  constructor
  · exact fun h => ⟨fun i p => h.nontrivial i p.1 p.2,h.four_iff⟩
  rintro ⟨cf,spec⟩
  have upper := (spec k).mpr le_rfl
  refine ⟨?_,fun i r c => cf i ⟨r,c⟩,upper,?_⟩
  · obtain ⟨l,u,v,r,act⟩ := upper
    funext i
    have z := congrFun (act (fun _ => false)) (.inl i)
    simp only [run,Layer.zero] at z
    exact z.symm
  intro W e L U V R inj eq pres
  obtain ⟨a,ia,h⟩ := force (fun b => (spec b).mp) inj eq pres
  refine ⟨a,ia,fun j => ?_⟩
  obtain ⟨out,⟨_,⟨i,rfl⟩,g⟩,fixed⟩ := h j
  exact ⟨out,⟨i,g⟩,fixed.1,fixed.2⟩

end
end Q1Grover.Borrowed.DirectSum
