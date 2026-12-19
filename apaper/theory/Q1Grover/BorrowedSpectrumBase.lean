import Q1Grover.BorrowedExact

/-! Thresholds between the data-only class and the saturation budget.
Nontrivial direct summands of widths 2 and 3 provide all padding except
one wire, which could otherwise replace a borrowed wire. -/
namespace Q1Grover.Borrowed
open Ambient Combine

variable {I J : Type} {F : State I → State I} {b k n : Nat}

/-- A simultaneous renaming of inputs and outputs costs no gates. -/
theorem Ambient.Four.rename (h : Four F b) (p : I ≃ J) :
    Four (fun t => F (t ∘ p) ∘ p.symm) b := by
  obtain ⟨L,U,V,R,act⟩ := h
  let e := Equiv.sumCongr p (Equiv.refl (Fin b))
  refine ⟨relabel e L,relabel e U,relabel e V,relabel e R,fun s => ?_⟩
  funext w
  obtain ⟨i,rfl⟩ := e.surjective w
  change (run _ _ _ _ s ∘ e) i = _
  rw [run,relabel_act,relabel_act,relabel_act,relabel_act,← run,act]
  cases i with
  | inl j =>
    change F ((s ∘ Sum.inl) ∘ p) j = F ((s ∘ Sum.inl) ∘ p) (p.symm (p j))
    rw [p.symm_apply_apply]
  | inr => rfl

theorem Combine.Hard.four_iff (h : Hard F k) (b : Nat) : Four F b ↔ k ≤ b := by
  classical
  refine ⟨?_,fun le => Four.mono h.upper le⟩
  rintro ⟨L,U,V,R,act⟩
  let e : I → I ⊕ Fin b := Sum.inl
  have data (s) : run L U V R s ∘ e = F (s ∘ e) := by rw [act]; rfl
  have clean (t) (ht : Clean (Set.range e) t) : Clean (Set.range e) (run L U V R t) := by
    rw [act]
    rintro (i|j) out
    · exact (out ⟨i,rfl⟩).elim
    exact ht _ out
  obtain ⟨a,inj,ha⟩ := h.lower Sum.inl_injective data clean
  have exists_index (i) : ∃ j, a i = .inr j := by
    cases eq : a i with
    | inl j => exact ((ha i).1 ⟨j,eq.symm⟩).elim
    | inr j => exact ⟨j,rfl⟩
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice exists_index
  have one : Function.Injective j := by
    intro x y eq
    apply inj
    rw [hj,hj,eq]
  simpa using Fintype.card_le_of_injective j one

def Threshold (n k : Nat) : Prop :=
  ∃ F : State (Fin n) → State (Fin n), ∀ b, Four F b ↔ k ≤ b

theorem Combine.Block.threshold (h : Block n k) : Threshold n k := by
  obtain ⟨I,inst,F,size,f⟩ := h
  let p := Fintype.equivFinOfCardEq size
  refine ⟨fun t => F (t ∘ p) ∘ p.symm,fun b => ?_⟩
  rw [← f.four_iff]
  refine ⟨?_,fun g => g.rename p⟩
  intro g
  have back := g.rename p.symm
  have cancel (t : State I) : (t ∘ p.symm) ∘ p = t := by funext i; simp
  simpa only [Equiv.symm_symm,cancel] using back

theorem threshold_zero (n : Nat) : Threshold n 0 := by
  refine ⟨id,fun b => iff_of_true ?_ (Nat.zero_le b)⟩
  refine ⟨.empty,.empty,.empty,.empty,fun s => ?_⟩
  simp only [run, Layer.empty_act]
  funext w; cases w <;> rfl

theorem block_three : Block 3 0 := by
  let m := Probe.rows (n := 3) [1,3,7]
  let d := Probe.rows (n := 3) [3,6,4]
  obtain ⟨G,model,h⟩ := Table.realize (k := 0) m d [(0,1)] [(1,2)] [] []
    (by unfold m d; decide +kernel)
  refine ⟨Fin 3,inferInstance,G,by simp,model.zero,model.nontrivial,h,?_⟩
  intro W e L U V R _ _ _
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Combine.Block.pad (h : Block n k) {m : Nat} (width : n + 2 ≤ m) :
    Block m k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m ≤ n + 3
    · rcases (show m = n + 2 ∨ m = n + 3 from by omega) with rfl|rfl
      · exact h.add block_two
      exact h.add block_three
    have ext := (ih (m - 2) (by omega) (by omega)).add block_two
    rwa [show m - 2 + 2 = m by omega,Nat.add_zero] at ext

/-- The only additional base case is the second threshold at width nine. -/
theorem block_of_budget (nineTwo : Block 9 2) (pos : 0 < k) (le : k ≤ worst n) : Block n k := by
  unfold worst at le
  by_cases one : k = 1
  · subst k
    have cases : n = 5 ∨ n = 6 ∨ 5 + 2 ≤ n := by split at le <;> omega
    rcases cases with rfl|rfl|width
    · exact Profile5.block
    · exact Profile6.block
    exact Profile5.block.pad width
  by_cases two : k = 2
  · subst k
    have cases : n = 8 ∨ n = 9 ∨ 8 + 2 ≤ n := by split at le <;> omega
    rcases cases with rfl|rfl|width
    · exact Profile8.block
    · exact nineTwo
    exact Profile8.block.pad width
  have base := block_triple Profile9.block Profile12.block Profile15.block k (by omega)
  rcases (show n = 3*k ∨ 3*k + 2 ≤ n by split at le <;> omega) with rfl|width
  · exact base
  exact base.pad width

end Q1Grover.Borrowed
