import Q1Grover.DirectSum.Block
import Q1Grover.Minimum.Deadline

/-! At most three layers: for an arbitrary block diagonal target it
suffices to delete every crossing. Both the original slots and all
internal gates are preserved. The complement need not be the identity. -/
namespace Q1Grover.Borrowed.DirectSum
open Layer Ambient
open BorrowedExample (induced induced_act dataWires)

variable {W : Type} {D : W → Prop} {L U V : Layer W}
  {n : Nat} {F : State (Fin n) → State (Fin n)} {e : Fin n → W}

private theorem restricted_diff (D : W → Prop) (U V : Layer W) :
    (U.diff V).restrict D = (U.restrict D).diff (V.restrict D) := by
  have eq : ((U.diff V).restrict D).gate = ((U.restrict D).diff (V.restrict D)).gate := by
    funext i j
    apply propext
    simp only [restrict,diff,Layer.filter]
    tauto
  generalize (U.diff V).restrict D = A at eq ⊢
  generalize (U.restrict D).diff (V.restrict D) = B at eq ⊢
  cases A; cases B; simp_all

private theorem reduced_short (h : Split D (run L U V empty)) (red : Reduced U V)
    (s : State W) :
    Agree D (run L U V empty s) (run (L.restrict D) (U.restrict D) (V.restrict D) empty s) := by
  have none {i a j} (p : Path D L U i a j) : False := by
    rcases p.routes h.separated red with ⟨⟨_,_,r⟩,_⟩|⟨r,_⟩ <;> exact r
  have front : Side D L U V empty := ⟨h.separated,red,fun _ _ _ p => (none p).elim⟩
  have back : Side D empty V U L :=
    ⟨h.rev.separated,red.symm,fun _ _ _ p => False.elim p.2.2.2.1⟩
  have f (x) : front.direct.act x = x :=
    funext fun _ => keep (L := front.direct) (fun ⟨_,_,p⟩ => none p) _
  have r (x) : back.direct.act x = x :=
    funext fun _ => keep (L := back.direct) (fun ⟨_,_,p⟩ => p.2.2.2.1) _
  have z (x) : ((empty : Layer W).restrict D).act x = x :=
    funext fun _ => keep (fun ⟨_,g⟩ => g.1) _
  have eq := front.project back h.left s
  rw [z,r,f] at eq
  simpa only [run,empty_act] using eq

theorem short_delete (h : Split D (run L U V empty)) (s : State W) :
    Agree D (run L U V empty s) (run (L.restrict D) (U.restrict D) (V.restrict D) empty s) := by
  have pre : Split D (run L (U.diff V) (V.diff U) empty) := by rwa [trim]
  have eq := reduced_short pre (diff_reduced U V) s
  rwa [trim,restricted_diff,restricted_diff,trim] at eq

theorem short_component (inj : Function.Injective e)
    (eq : ∀ s, run L U V empty s ∘ e = F (s ∘ e))
    (pres : ∀ s, Clean (Set.range e) s → Clean (Set.range e) (run L U V empty s))
    (x : State (Fin n)) :
    run (induced inj L) (induced inj U) (induced inj V) empty x = F x := by
  let t := Function.extend e x (fun _ => false)
  have ext : t ∘ e = x := funext (inj.extend_apply x (fun _ => false))
  have same := short_delete (split_of_action eq pres) t
  have act := eq t
  have cut : run L U V empty t ∘ e = run (L.restrict (dataWires e))
      (U.restrict (dataWires e)) (V.restrict (dataWires e)) empty t ∘ e :=
    funext fun i => same _ ⟨i,rfl⟩
  rw [cut,run,empty_act,induced_act inj,induced_act inj,induced_act inj,ext] at act
  rwa [run,empty_act]

theorem short_plain (inj : Function.Injective e)
    (eq : ∀ s, run L U V empty s ∘ e = F (s ∘ e))
    (pres : ∀ s, Clean (Set.range e) s → Clean (Set.range e) (run L U V empty s)) :
    Minimum.Plain F 3 := by
  refine ⟨[induced inj L,induced inj U,induced inj V],le_rfl,fun x => ?_⟩
  have a := short_component inj eq pres x
  rw [run,empty_act] at a
  exact a

end Q1Grover.Borrowed.DirectSum
