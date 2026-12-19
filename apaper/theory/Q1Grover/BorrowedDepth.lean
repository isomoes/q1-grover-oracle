import Q1Grover.BorrowedSchedule

/-! Depth threshold for arbitrary borrowed workspace. `D` marks the data
wires. `Only D` excludes every gate touching a non-data wire. -/

namespace Q1Grover.Borrowed

open Layer

variable {W : Type} {D : W → Prop} {L U V R : Layer W}

private theorem reduced_four (p : Protected D (run L U V R))
    (g : Independent D (run L U V R)) (r : Reduced U V) :
    ∃ X Y Z : Layer W, Only D X ∧ Only D Y ∧ Only D Z ∧ ∀ s,
      run L U V R s = (R.restrict D).act
        (Z.act (Y.act (X.act ((L.restrict D).act s)))) := by
  have h := p.shape r
  have k := p.rev.shape r.symm
  obtain ⟨X,Y,Z,x,y,z,sch⟩ := schedule h k
  refine ⟨X,Y,Z,x,y,z,?_⟩
  intro s
  rw [project h k p.restores g, sch]

/-- Five data matchings suffice for every four-layer implementation with
strict return, even when the borrowed wires can interact with one another. -/
theorem four_to_five (f : Restores D (run L U V R)) (g : Independent D (run L U V R)) :
    ∃ X Y Z : Layer W, Only D X ∧ Only D Y ∧ Only D Z ∧ ∀ s,
      run L U V R s = (R.restrict D).act
        (Z.act (Y.act (X.act ((L.restrict D).act s)))) := by
  rw [← trim L U V R] at f g ⊢
  exact reduced_four (protect f g) g (diff_reduced U V)

private theorem reduced_three (p : Protected D (run L U V empty))
    (g : Independent D (run L U V empty)) (r : Reduced U V) (s : State W) :
    run L U V empty s =
      run (L.restrict D) (U.restrict D) (V.restrict D) empty s := by
  have h := p.shape r
  have k := p.rev.shape r.symm
  have noA (j : W) : ¬(extra h).Target j := by
    rintro ⟨_,_,_,_,ha,u,v⟩
    exact (h ha u v).2.1
  have noB (j : W) : ¬(extra k).Target j := by
    rintro ⟨_,_,_,_,_,u,_⟩
    exact u
  have noR (j : W) : ¬((empty : Layer W).restrict D).Target j :=
    fun ⟨_,u⟩ => u.1
  rw [project h k p.restores g, run, empty_act]
  have eA (t : State W) : (extra h).act t = t := funext fun i => keep (noA i) t
  have eB (t : State W) : (extra k).act t = t := funext fun i => keep (noB i) t
  rw [eA, eB]
  exact funext fun i => keep (noR i) _

private theorem restrict_diff (D : W → Prop) (U V : Layer W) :
    (U.diff V).restrict D = (U.restrict D).diff (V.restrict D) := by
  have e : ((U.diff V).restrict D).gate = ((U.restrict D).diff (V.restrict D)).gate := by
    funext i j
    apply propext
    exact ⟨fun ⟨⟨u,h⟩,d⟩ => ⟨⟨u,d⟩, fun t => h t.1⟩,
      fun ⟨⟨u,d⟩,h⟩ => ⟨⟨u,fun v => h ⟨v,d⟩⟩,d⟩⟩
  generalize (U.diff V).restrict D = A at e ⊢
  generalize (U.restrict D).diff (V.restrict D) = B at e ⊢
  cases A; cases B; simp_all

/-- At depth at most three, simply drop every gate incident on a borrowed
wire. Empty padding stays empty, so this preserves any smaller bound too. -/
theorem three_delete (f : Restores D (run L U V empty))
    (g : Independent D (run L U V empty)) (s : State W) :
    run L U V empty s =
      run (L.restrict D) (U.restrict D) (V.restrict D) empty s := by
  rw [← trim L U V empty] at f g ⊢
  rw [reduced_three (protect f g) g (diff_reduced U V), restrict_diff, restrict_diff, trim]

end Q1Grover.Borrowed
