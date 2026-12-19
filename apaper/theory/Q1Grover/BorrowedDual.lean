import Q1Grover.BorrowedBridge
import Mathlib.Data.Fintype.Pi

/-! Reversing each CNOT in place transports linear functionals by inverse
transpose. Coefficients are evaluations on pulses, so a functional supported
on five wires needs no enumeration of the ambient wires. -/

namespace Q1Grover.Borrowed

open BorrowedExample (dataWires five target)

variable {W : Type} {L U V R : Layer W} {e : Fin 5 → W}

def Layer.dual (L : Layer W) : Layer W where
  gate i j := L.gate j i
  out_eq f g := L.in_eq f g
  in_eq f g := L.out_eq f g
  separate f g := L.separate g f

@[simp] theorem Layer.dual_dual (L : Layer W) : L.dual.dual = L := rfl

def addBits (x y : State W) : State W := fun i => x i ^^ y i

theorem Layer.act_addBits (L : Layer W) (x y : State W) :
    L.act (addBits x y) = addBits (L.act x) (L.act y) := by
  funext i
  by_cases hi : L.Target i
  · obtain ⟨j,g⟩ := hi
    simp only [addBits, Layer.hit g]
    exact (by decide : ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) =
      (a ^^ c ^^ (b ^^ d))) _ _ _ _
  simp only [addBits, Layer.keep hi]

def LinearBit (f : State W → Bool) :=
  ∀ x y, f (addBits x y) = (f x ^^ f y)

theorem LinearBit.pre {f : State W → Bool} (hf : LinearBit f) (L : Layer W) :
    LinearBit (f ∘ L.act) := by
  intro x y
  simp only [Function.comp_apply, Layer.act_addBits, hf _ _]

theorem Layer.dual_coeff (L : Layer W) {f : State W → Bool} (hf : LinearBit f) :
    L.dual.act (f ∘ pulse) = (f ∘ L.act) ∘ pulse := by
  funext i
  by_cases hi : L.Source i
  · obtain ⟨j,g⟩ := hi
    have step : L.act (pulse i) = addBits (pulse i) (pulse j) := by
      funext k
      by_cases hk : j = k
      · subst k
        rw [Layer.hit g, pulse_self, addBits, pulse_self]
      simp only [addBits, pulse_ne hk, Bool.xor_false]
      by_cases ht : L.Target k
      · obtain ⟨a,h⟩ := ht
        rw [Layer.hit h, pulse_ne (show i ≠ a from fun eq => hk (L.out_eq (eq ▸ g) h))]
        simp
      exact Layer.keep ht _
    rw [Layer.hit (show L.dual.gate j i from g)]
    simp only [Function.comp_apply, step, hf _ _]
  rw [Layer.keep (show ¬L.dual.Target i from hi)]
  simp only [Function.comp_apply, Layer.pulse_fixed hi]

theorem run_dual_coeff (L U V R : Layer W) {f : State W → Bool} (hf : LinearBit f) :
    run L.dual U.dual V.dual R.dual (f ∘ pulse) = (f ∘ run R V U L) ∘ pulse := by
  rw [run, L.dual_coeff hf, U.dual_coeff (hf.pre L),
    V.dual_coeff ((hf.pre L).pre U), R.dual_coeff (((hf.pre L).pre U).pre V)]
  rfl

def dot5 (x y : State (Fin 5)) : Bool :=
  (x 0 && y 0) ^^ (x 1 && y 1) ^^ (x 2 && y 2) ^^ (x 3 && y 3) ^^ (x 4 && y 4)

def dualTarget (x : State (Fin 5)) : State (Fin 5) :=
  five (x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4) (x 1 ^^ x 2)
    (x 1 ^^ x 3 ^^ x 4) (x 0 ^^ x 1 ^^ x 2) (x 3)

theorem dualTarget_pair (x y : State (Fin 5)) :
    dot5 (dualTarget x) (target y) = dot5 x y := by
  have test : ∀ a b c d e p q r s t : Bool,
      dot5 (dualTarget (five a b c d e)) (target (five p q r s t)) =
      dot5 (five a b c d e) (five p q r s t) := by decide +kernel
  exact test (x 0) (x 1) (x 2) (x 3) (x 4) (y 0) (y 1) (y 2) (y 3) (y 4)

def blockForm (e : Fin 5 → W) (x : State (Fin 5)) (s : State W) := dot5 x (s ∘ e)

theorem blockForm_linear (e : Fin 5 → W) (x : State (Fin 5)) :
    LinearBit (blockForm e x) := by
  intro s t
  have dist : ∀ a b c : Bool, (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by decide
  simp only [blockForm, dot5, Function.comp_apply, addBits, dist]
  simp only [Bool.xor_assoc, Bool.xor_left_comm]

theorem blockForm_clean (e : Fin 5 → W) (x : State (Fin 5)) :
    Clean (dataWires e) (blockForm e x ∘ pulse) := by
  intro i hi
  have hz (j) : pulse i (e j) = false := pulse_ne fun h => hi ⟨j,h.symm⟩
  simp [blockForm, dot5, hz]

theorem blockForm_data (inj : Function.Injective e) (x : State (Fin 5)) :
    (blockForm e x ∘ pulse) ∘ e = x := by
  funext i
  fin_cases i <;> simp [blockForm, dot5, pulse, inj.eq_iff]

/-- The specified output rows alone determine the dual on clean inputs. -/
theorem run_dual_clean (inj : Function.Injective e)
    (h : ∀ s, run L U V R s ∘ e = target (s ∘ e))
    (s : State W) (hs : Clean (dataWires e) s) :
    Clean (dataWires e) (run L.dual U.dual V.dual R.dual s) ∧
    run L.dual U.dual V.dual R.dual s ∘ e = dualTarget (s ∘ e) := by
  have coeff : blockForm e (s ∘ e) ∘ pulse = s := by
    funext i
    by_cases hi : dataWires e i
    · obtain ⟨j,rfl⟩ := hi
      exact congrFun (blockForm_data inj (s ∘ e)) j
    exact (blockForm_clean e _ i hi).trans (hs i hi).symm
  have pull : blockForm e (s ∘ e) ∘ run R V U L = blockForm e (dualTarget (s ∘ e)) := by
    funext t
    have ht := h (run R V U L t)
    rw [undo] at ht
    simp only [Function.comp_apply, blockForm, ht, dualTarget_pair]
  have eq := run_dual_coeff L U V R (blockForm_linear e (s ∘ e))
  rw [coeff, pull] at eq
  rw [eq]
  exact ⟨blockForm_clean e _, blockForm_data inj _⟩

variable {D : W → Prop}

/-- A finite coefficient vector vanishing on D represents a functional
vanishing on states supported on D. -/
theorem outside_form [Finite W] (s : State W) (hs : ∀ i, D i → s i = false) :
    ∃ f : State W → Bool, LinearBit f ∧ f ∘ pulse = s ∧
      ∀ t, Clean D t → f t = false := by
  classical
  letI := Fintype.ofFinite W
  suffices ∀ A : Finset W, (∀ i, i ∉ A → s i = false) →
      ∃ f : State W → Bool, LinearBit f ∧ f ∘ pulse = s ∧
        ∀ t, Clean D t → f t = false from this .univ (by simp)
  intro A
  induction A using Finset.induction_on generalizing s with
  | empty =>
    intro hz
    exact ⟨fun _ => false, fun _ _ => rfl, funext fun i => (hz i (by simp)).symm,
      fun _ _ => rfl⟩
  | @insert i A hi ih =>
    intro hz
    let r : State W := fun j => if j = i then false else s j
    obtain ⟨f,hf,cf,zf⟩ := ih r (by intro j hj; simp [r, hs j hj]) (by
      intro j hj
      by_cases h : j = i
      · simp [r,h]
      simp [r,h,hz j (by simp [h,hj])])
    refine ⟨fun t => f t ^^ (s i && t i), ?_, ?_, ?_⟩
    · intro x y
      simp only [hf x y]
      exact (by decide : ∀ a b c d e : Bool, (a ^^ b ^^ (c && (d ^^ e))) =
        (a ^^ (c && d) ^^ (b ^^ (c && e)))) _ _ _ _ _
    · funext j
      have eq : f (pulse j) = r j := congrFun cf j
      by_cases h : j = i
      · subst j; simp [eq,r]
      simp [eq,r,h,pulse_ne h]
    · intro t ht
      by_cases h : D i
      · simp [zf t ht, hs i h]
      simp [zf t ht, ht i h]

/-- Invariance of the data subspace implies invariance of its annihilator
under the inverse transpose. -/
theorem run_dual_outside [Finite W]
    (pres : ∀ t, Clean D t → Clean D (run L U V R t))
    (s : State W) (hs : ∀ i, D i → s i = false) :
    ∀ i, D i → run L.dual U.dual V.dual R.dual s i = false := by
  classical
  letI := Fintype.ofFinite W
  let F : {t : State W // Clean D t} → {t : State W // Clean D t} :=
    fun t => ⟨run L U V R t.val, pres _ t.property⟩
  have inj : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    simpa [F] using congrArg (fun t => run R V U L t.val) hab
  obtain ⟨f,hf,rfl,hz⟩ := outside_form s hs
  intro i hi
  have clean : Clean D (pulse i) := fun j hj => pulse_ne fun eq => hj (eq ▸ hi)
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj ⟨pulse i,clean⟩
  have eq : run L U V R t.val = pulse i := congrArg Subtype.val ht
  rw [run_dual_coeff L U V R hf, Function.comp_apply, Function.comp_apply, ← eq, undo]
  exact hz _ t.property

/-- For a block diagonal circuit, the dual data output is specified even
with arbitrary input on the complementary block. -/
theorem run_dual_block [Finite W] (inj : Function.Injective e)
    (h : ∀ s, run L U V R s ∘ e = target (s ∘ e))
    (pres : ∀ t, Clean (dataWires e) t → Clean (dataWires e) (run L U V R t))
    (s : State W) :
    run L.dual U.dual V.dual R.dual s ∘ e = dualTarget (s ∘ e) := by
  let t := blockForm e (s ∘ e) ∘ pulse
  have ht : t ∘ e = s ∘ e := blockForm_data inj _
  have hz : ∀ i, dataWires e i → addBits s t i = false := by
    rintro _ ⟨j,rfl⟩
    have eq : t (e j) = s (e j) := congrFun ht j
    simp [addBits, eq]
  have out := (run_dual_clean inj h t (blockForm_clean e _)).2
  rw [ht] at out
  rw [← out]
  funext i
  have eq := run_dual_outside pres _ hz (e i) ⟨i,rfl⟩
  simp only [run, Layer.act_addBits] at eq
  exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ eq

end Q1Grover.Borrowed
