import Q1Grover.BorrowedNineCopiesLocal

/-! Parallel constructions and sharp four-layer bounds for the cyclic block.
Only the lower bounds depend on `Rigidity`. -/
namespace Q1Grover.Borrowed.Nine.Copies

open Q1Grover.Borrowed.Copies (DisjointCopies parallel local_act off_act parallel_cost)
variable {k b : Nat}

theorem five : ∃ L U E V R : Layer (Wires k b), ∀ s,
    R.act (V.act (E.act (U.act (L.act s)))) = goal s := by
  obtain ⟨L,U,E,V,R,eq⟩ := local_five
  have d := data_copies (k := k) (b := b)
  refine ⟨parallel d L,parallel d U,parallel d E,parallel d V,parallel d R,?_⟩
  intro s
  funext w
  rcases w with ⟨i,j⟩|a
  · have local_eq : (parallel d R).act ((parallel d V).act ((parallel d E).act
        ((parallel d U).act ((parallel d L).act s)))) ∘ block i = target (s ∘ block i) := by
      rw [local_act,local_act,local_act,local_act,local_act,eq]
    exact congrFun local_eq j
  have no (i : Fin k) (j : I) : block i j ≠ (Sum.inr a : Wires k b) := by simp [block]
  simp only [off_act d no,goal]

/-- Give copy i the three consecutive workspace indices starting at 3i. -/
def twelve (h : 3*k ≤ b) (i : Fin k) (j : Fin 12) : Wires k b :=
  if hj : j.val < 9 then block i ⟨j.val,hj⟩ else .inr ⟨3*i.val + (j.val-9),by omega⟩

theorem twelve_copies (h : 3*k ≤ b) : DisjointCopies (twelve h) := by
  intro i t a c eq
  unfold twelve block at eq
  split at eq <;> split at eq <;> simp at eq
  · exact ⟨eq.1,Fin.ext eq.2⟩
  · exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem twelve_input (h : 3*k ≤ b) (i : Fin k) (s : State (Wires k b)) :
    s ∘ twelve h i = extend (s ∘ block i) (fun j => s (.inr ⟨3*i.val+j.val,by omega⟩)) := by
  funext j
  simp only [Function.comp_apply,twelve,extend]
  split <;> rfl

theorem four_cost (h : 3*k ≤ b) : ∃ L U V R : Layer (Wires k b),
    (∀ s, run L U V R s = goal s) ∧ L.cost + U.cost + V.cost + R.cost = 24*k := by
  obtain ⟨L,U,V,R,l,u,v,r,eq⟩ := local_four
  have d := twelve_copies h
  refine ⟨parallel d L,parallel d U,parallel d V,parallel d R,?_,?_⟩
  · intro s
    have same (i : Fin k) :
        run (parallel d L) (parallel d U) (parallel d V) (parallel d R) s ∘ twelve h i =
          goal s ∘ twelve h i := by
      simp only [run,local_act]
      rw [twelve_input,twelve_input]
      exact eq _ _
    funext w
    rcases w with ⟨i,j⟩|a
    · have pos : twelve h i ⟨j.val,by omega⟩ = .inl (i,j) := by simp [twelve,block]
      rw [← pos]
      exact congrFun (same i) _
    by_cases used : ∃ i j, twelve h i j = .inr a
    · obtain ⟨i,j,hj⟩ := used
      rw [← hj]
      exact congrFun (same i) j
    have no (i : Fin k) (j : Fin 12) : twelve h i j ≠ .inr a := fun e => used ⟨i,j,e⟩
    simp only [run,off_act d no,goal]
  · simp only [parallel_cost,l,u,v,r]
    omega

theorem four (h : 3*k ≤ b) : ∃ L U V R : Layer (Wires k b), ∀ s,
    run L U V R s = goal s := by
  obtain ⟨_,_,_,_,act,_⟩ := four_cost h
  exact ⟨_,_,_,_,act⟩

theorem four_iff (rig : Rigidity) (k b : Nat) :
    (∃ L U V R : Layer (Wires k b), ∀ s, run L U V R s = goal s) ↔ 3*k ≤ b :=
  ⟨fun ⟨_,_,_,_,act⟩ => lower rig act,four⟩

theorem threshold (rig : Rigidity) (pos : 0 < k) (b : Nat) :
    (∃ L U E V R : Layer (Wires k b), ∀ s, R.act (V.act (E.act (U.act (L.act s)))) = goal s) ∧
    ((∃ L U V R : Layer (Wires k b), ∀ s, run L U V R s = goal s) ↔ 3*k ≤ b) ∧
    ∀ U V R : Layer (Wires k b), ¬∀ s, run .empty U V R s = goal s :=
  ⟨five,four_iff rig k b,no_three rig pos⟩

theorem optimal_cost (rig : Rigidity) (h : 3*k ≤ b) :
    (∃ L U V R : Layer (Wires k b), (∀ s, run L U V R s = goal s) ∧
      L.cost + U.cost + V.cost + R.cost = 24*k) ∧
    ∀ L U V R : Layer (Wires k b), (∀ s, run L U V R s = goal s) →
      24*k ≤ L.cost + U.cost + V.cost + R.cost :=
  ⟨four_cost h,fun _ _ _ _ => cost_lower rig⟩

end Q1Grover.Borrowed.Nine.Copies
