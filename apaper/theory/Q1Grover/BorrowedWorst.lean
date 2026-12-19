import Q1Grover.BorrowedCombine
import Q1Grover.BorrowedThreshold

/-! Conditional lower bounds for every data width. Only the three
multiples of three used as induction bases and the five-wire block need
composable certificates; the six- and eight-wire witnesses stand alone. -/

namespace Q1Grover.Borrowed.Combine

open Classical

def worst (n : Nat) :=
  if n = 3 ∨ n = 6 ∨ n % 3 = 1 then n / 3 - 1 else n / 3

def Attains (n k : Nat) : Prop :=
  ∃ (W : Type) (_inst : Fintype W) (D : W → Prop) (L U V R : Layer W),
    Width.dataCount D = n ∧ Restores D (run L U V R) ∧ Independent D (run L U V R) ∧
    k ≤ kStar D L U V R

def Block (n k : Nat) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (F : State I → State I), Fintype.card I = n ∧ Hard F k

theorem Block.add {n k m l : Nat} (a : Block n k) (b : Block m l) :
    Block (n + m) (k + l) := by
  obtain ⟨I,fi,F,hi,f⟩ := a
  obtain ⟨J,fj,G,hj,g⟩ := b
  exact ⟨I ⊕ J,inferInstance,tensor F G,by rw [Fintype.card_sum,hi,hj],f.add g⟩

private def blockData {I W : Type} (e : I → W) (w : W) := ∃ i, e i = w

/-- Apply the external-wire requirement to a minimizing representative
of the complete action, including restoration on all borrowed inputs. -/
theorem Block.attains {n k : Nat} (b : Block n k) : Attains n k := by
  obtain ⟨I,fi,F,hi,f⟩ := b
  obtain ⟨L,U,V,R,h⟩ := f.upper
  let e : I → I ⊕ Fin k := Sum.inl
  let D := blockData e
  have count : Width.dataCount D = n := by
    have eq : Finset.univ.filter D = Finset.univ.image e := by
      ext w; simp [D,blockData]
    have inj : Function.Injective e := Sum.inl_injective
    rw [Width.dataCount,eq,Finset.card_image_of_injOn (fun _ _ _ _ h => inj h),
      Finset.card_univ,hi]
  have rest : Restores D (run L U V R) := by
    rintro s (i|j) out
    · exact (out ⟨i,rfl⟩).elim
    rw [h]; rfl
  have data (s) : run L U V R s ∘ e = F (s ∘ e) := by rw [h]; rfl
  refine ⟨I ⊕ Fin k,inferInstance,D,L,U,V,R,count,rest,?_,?_⟩
  · rintro s t agree _ ⟨i,rfl⟩
    have eq : s ∘ e = t ∘ e := funext fun j => agree _ ⟨j,rfl⟩
    exact congrFun ((data s).trans ((congrArg F eq).trans (data t).symm)) i
  obtain ⟨P,Q,S,T,eq,width⟩ := kStar_attained D L U V R
  have pres (t) (ht : Clean D t) : Clean D (run P Q S T t) := by
    rw [eq]
    exact fun w hw => (rest t w hw).trans (ht w hw)
  obtain ⟨a,inj,ha⟩ := f.lower (e := e) Sum.inl_injective (by rw [eq]; exact data) pres
  have sub : Finset.univ.image a ⊆ usedBorrowed D P Q S T := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨out,⟨j,g⟩,_⟩ := ha i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,out,fun idle => ?_⟩
    exact g.elim (fun gate => idle.1.2 ⟨e j,gate⟩) (fun gate => idle.1.1 ⟨e j,gate⟩)
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (fun _ _ _ _ h => inj h),Finset.card_univ,
    Fintype.card_fin,width] at bound
  exact bound

theorem attains_zero (n : Nat) : Attains n 0 := by
  refine ⟨Fin n,inferInstance,fun _ => True,.empty,.empty,.empty,.empty,
    by simp [Width.dataCount],?_,?_,Nat.zero_le _⟩
  · exact fun _ _ h => (h trivial).elim
  intro s t h
  simpa only [run,Layer.empty_act] using h

/-- A single CNOT changes the target row and the control column. -/
theorem block_two : Block 2 0 := by
  let C : Layer Bool := {
    gate := fun i j => i = false ∧ j = true
    out_eq := fun h g => h.2.trans g.2.symm
    in_eq := fun h g => h.1.trans g.1.symm
    separate := fun h g => Bool.false_ne_true (g.1.symm.trans h.2) }
  have gate : C.gate false true := ⟨rfl,rfl⟩
  refine ⟨Bool,inferInstance,C.act,by simp,Layer.zero C,?_,?_,?_⟩
  · intro i row col
    have changed : C.act (pulse false) true ≠ pulse false true := by
      simp [Layer.hit gate,pulse_ne Bool.false_ne_true]
    cases i
    · exact changed (congrFun col true)
    · exact changed (row (pulse false))
  · refine ⟨parallel C .empty,.empty,.empty,.empty,fun s => ?_⟩
    simp only [run,Layer.empty_act]
    funext i
    cases i with
    | inl j => exact congrFun (parallel_left C .empty s) j
    | inr j => exact Fin.elim0 j
  intro W e L U V R _ _ _
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem block_triple (h9 : Block 9 3) (h12 : Block 12 4) (h15 : Block 15 5)
    (r : Nat) (hr : 3 ≤ r) : Block (3 * r) r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases small : r < 6
    · have cases : r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases cases with rfl|rfl|rfl
      · exact h9
      · exact h12
      · exact h15
    have b := (ih (r - 3) (by omega) (by omega)).add h9
    rwa [show 3 * (r - 3) + 9 = 3 * r by omega,show r - 3 + 3 = r by omega] at b

/-- The residue-one construction uses two CNOT blocks beyond the base
case 10 = 5 + 5. Thus no identity coordinate is needed for padding. -/
theorem lower_all (h5 : Block 5 1) (h6 : Attains 6 1) (h8 : Attains 8 2)
    (h9 : Block 9 3) (h12 : Block 12 4) (h15 : Block 15 5) (n : Nat) :
    Attains n (worst n) := by
  by_cases small : n < 12
  · by_cases tiny : n < 5
    · rw [show worst n = 0 by unfold worst; split <;> omega]
      exact attains_zero n
    have cases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h5.attains
    · exact h6
    · exact (h5.add block_two).attains
    · exact h8
    · exact h9.attains
    · exact (h5.add h5).attains
    · exact (h9.add block_two).attains
  have triples := block_triple h9 h12 h15
  have b := triples (n / 3) (by omega)
  have cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases with h|h|h
  · rw [show worst n = n / 3 by unfold worst; split <;> omega]
    rw [show 3 * (n / 3) = n by omega] at b
    exact b.attains
  · have a := (triples (n / 3 - 1) (by omega)).add (block_two.add block_two)
    rw [show 3 * (n / 3 - 1) + (2 + 2) = n by omega] at a
    rw [show worst n = n / 3 - 1 by unfold worst; split <;> omega]
    exact a.attains
  have a := b.add block_two
  rw [show 3 * (n / 3) + 2 = n by omega] at a
  rw [show worst n = n / 3 by unfold worst; split <;> omega]
  exact a.attains

end Q1Grover.Borrowed.Combine
