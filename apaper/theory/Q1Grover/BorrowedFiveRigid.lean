import Q1Grover.BorrowedProfile5

/-! For the concrete five-wire witness, every layer of the five data
wires together with one external wire is forced. In particular no other
gate can access any of those six wires in a four-layer implementation. -/
namespace Q1Grover.Borrowed.Profile5
open Probe Probe.Port
open BorrowedExample (five target)
open Table (basis coordinate)

abbrev I := Fin 5

def unpack (s : State I) : State I :=
  five (s 0 ^^ s 3) (s 0 ^^ s 1 ^^ s 2 ^^ s 3) (s 0 ^^ s 1 ^^ s 3)
    (s 0 ^^ s 2 ^^ s 4) (s 0 ^^ s 2)

theorem model : Table.Model target matrix inverseTranspose := by
  have bits (k : Nat) : Cut.bits matrix k = target (Cut.bits basis k) := by
    have eq : matrix = BorrowedExample.matrix := funext (by decide +kernel)
    rw [eq]
    exact BorrowedExample.matrix_column k
  refine ⟨?_,?_,bits,unpack,?_,?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · intro i row _
    have changed : ∀ j : I, matrix j ≠ basis j := by decide +kernel
    exact changed i (Nat.eq_of_testBit_eq fun k => (congrFun (bits k) i).trans (row _))
  · intro s
    have test : ∀ a b c d e : Bool, ∀ j : I,
        unpack (target (five a b c d e)) j = five a b c d e j := by decide +kernel
    have eta : five (s 0) (s 1) (s 2) (s 3) (s 4) = s := by funext j; fin_cases j <;> rfl
    simpa only [eta] using funext (test (s 0) (s 1) (s 2) (s 3) (s 4))
  · funext i; fin_cases i <;> rfl
  intro k j
  by_cases hk : k < 5
  · have test : ∀ i j : I, unpack (fun a => decide (a = j)) i =
        (inverseTranspose j).testBit i.val := by decide +kernel
    rw [coordinate,dif_pos hk,show pulse j = fun a => decide (a = j) by
      funext a; simp [pulse]]
    exact test ⟨k,hk⟩ j
  rw [coordinate,dif_neg hk]
  have bound : ∀ i : I, inverseTranspose i < 2 ^ 5 := by decide
  exact (Nat.testBit_lt_two_pow ((bound j).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hk)))).symm

variable {W : Type} {e : I → W} {L U V R : Layer W}

structure Full (e : I → W) (L U V R : Layer W) (a : W) : Prop where
  outside : ¬inside e a
  left : L.gate (e 1) (e 2) ∧ L.gate (e 3) (e 4) ∧ L.gate (e 0) a
  front : U.gate (e 0) (e 3) ∧ U.gate (e 2) (e 4) ∧ U.gate a (e 1)
  back : V.gate (e 2) (e 1) ∧ V.gate (e 4) (e 3) ∧ V.gate (e 0) a
  right : R.gate (e 3) (e 0) ∧ R.gate (e 2) (e 4) ∧ R.gate a (e 1)
  row : ∀ s, run L U V R s a = s a
  col : run L U V R (pulse a) = pulse a

theorem rigid (inj : Function.Injective e)
    (act : ∀ s, run L U V R s ∘ e = target (s ∘ e))
    (pres : ∀ t, Clean (inside e) t → Clean (inside e) (run L U V R t)) :
    ∃ a, Full e L U V R a := by
  have obs := observe model inj act pres
  have fixed := cert.fixed verified inj obs
  obtain ⟨a,_,used⟩ := isolated inj pres (fun i j => verified.distinct i j) fixed
  obtain ⟨out,lg,ug,vg,rg,row,col⟩ := used 0
  obtain ⟨l,r,z,o⟩ := obs
  obtain ⟨rfl,rfl⟩ := cert.outer_eq verified o
  have test : onlyPair 0 (finish matrix inverseTranspose) cert.first cert.last 4
      (dst 2) (src 3) = true := by decide +kernel
  obtain ⟨u,v⟩ := forced_pair o test
  have left : U.gate (e 2) (e 4) := by
    rcases u with g|⟨g,_⟩
    · exact ((by decide : cert.first 2 ≠ free) (pass_first o.left g)).elim
    exact g
  have right : V.gate (e 4) (e 3) := by
    rcases v with g|⟨g,_⟩
    · exact ((by decide : cert.last 3 ≠ free) (pass_last o.right g)).elim
    exact g
  exact ⟨a 0,out,
    ⟨(o.left.src _ _).mp rfl,(o.left.src _ _).mp rfl,lg⟩,
    ⟨(fixed 0).front,left,ug⟩,⟨(fixed 0).back,right,vg⟩,
    ⟨(o.right.src _ _).mp rfl,(o.right.src _ _).mp rfl,rg⟩,row,col⟩

end Q1Grover.Borrowed.Profile5
