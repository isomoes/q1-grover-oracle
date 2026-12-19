import Q1Grover.Swap.Feasibility
import Q1Grover.Minimum.Deadline

/-! The five-slot cutoff for extracting direct transpositions is exact.
On a bidirected four-cycle one can exchange the two pairs of opposite
vertices in six layers, using neither diagonal. On a directed triangle a
fixed third vertex makes the otherwise impossible exchange feasible. -/

namespace Q1Grover.Borrowed.Swap
open Layer Minimum

abbrev Square := Bool × Bool

def link (i j : Square) := i.1 ≠ j.1

def opposite : Equiv.Perm Square where
  toFun i := (i.1,!i.2)
  invFun i := (i.1,!i.2)
  left_inv := by intro i; simp
  right_inv := by intro i; simp

private def cross (b : Bool) : Layer Square where
  gate i j := i.1 = false ∧ j = (true,i.2 ^^ b)
  out_eq f g := f.2.trans g.2.symm
  in_eq := by
    rintro ⟨a,x⟩ ⟨d,y⟩ k ⟨rfl,rfl⟩ ⟨rfl,g⟩
    cases b <;> simpa using g
  separate := by rintro i j k ⟨_,rfl⟩ ⟨h,_⟩; contradiction

private theorem along (b : Bool) (i j : Square) (e : (cross b).gate i j) :
    link i j := by
  rcases e with ⟨h,rfl⟩
  simp [link,h]

private theorem round (b : Bool) (x : State Square) (i : Square) :
    (cross b).act ((cross b).dual.act ((cross b).act x)) i = x (!i.1,i.2 ^^ b) := by
  have swap (a : Bool) :
      let j := (false,a)
      let k := (true,a ^^ b)
      let l := cross b
      l.act (l.dual.act (l.act x)) j = x k ∧ l.act (l.dual.act (l.act x)) k = x j := by
    intro j k l
    have g : l.gate j k := ⟨rfl,rfl⟩
    have u : l.dual.gate k j := g
    simp only [ctrl g,hit u,hit g,ctrl u]
    cases x j <;> cases x k <;> decide
  rcases i with ⟨_|_,a⟩
  · exact (swap a).1
  simpa using (swap (a ^^ b)).2

theorem square_lower : ¬ Feasible opposite (fun _ => link) := by
  intro h
  have m : opposite (false,false) ≠ (false,false) := by decide
  rcases (necessary h).2 _ m with ⟨_,_,_,_,_,u,_,_⟩ | ⟨_,_,_,_,_,_,u,_⟩ <;>
    exact u rfl

theorem square_six :
    Function.Involutive opposite ∧ (∀ i, opposite i ≠ i ∧ ¬ link i (opposite i)) ∧
    ∃ ls : List (Layer Square), ls.length = 6 ∧
      (∀ L ∈ ls, ∀ i j, L.gate i j → link i j) ∧
      ∀ x, applyLayers ls x = x ∘ opposite := by
  refine ⟨opposite.left_inv,?_,[cross false,(cross false).dual,cross false,
    cross true,(cross true).dual,cross true],rfl,?_,?_⟩
  · rintro ⟨a,b⟩
    cases b <;> simp [opposite,link]
  · intro L h i j g
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact along _ i j g
    · exact (along _ j i g).symm
    · exact along _ i j g
    · exact along _ i j g
    · exact (along _ j i g).symm
    exact along _ i j g
  intro x
  funext i
  simp only [applyLayers,List.foldl_cons,List.foldl_nil,round,Function.comp_apply]
  simp [opposite]

def arc (i j : Fin 3) :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

/-- Without the third vertex the induced graph never writes wire 0. -/
theorem triangle_pair (ls : List (Layer (Fin 2)))
    (ok : ∀ L ∈ ls, ∀ i j, L.gate i j → arc i.castSucc j.castSucc) :
    ¬ ∀ x, applyLayers ls x = x ∘ Equiv.swap 0 1 := by
  have fixed (x : State (Fin 2)) : applyLayers ls x 0 = x 0 := by
    induction ls generalizing x with
    | nil => rfl
    | cons l ls ih =>
      have no : ¬ l.Target 0 := by
        rintro ⟨i,g⟩
        have bad := ok l (List.mem_cons_self ..) i 0 g
        fin_cases i <;> simp [arc] at bad
      change applyLayers ls (l.act x) 0 = _
      rw [ih (fun L h => ok L (List.mem_cons_of_mem _ h)),keep no]
  intro w
  have v := fixed (pulse 0)
  rw [w,Function.comp_apply,Equiv.swap_apply_left,pulse_self,pulse_ne (by decide)] at v
  contradiction

theorem triangle_lower : ¬ Feasible (Equiv.swap 0 1) (fun _ => arc) := by
  intro h
  have e := ((static_iff _ arc).mp h).2 1 (by decide)
  simp [arc] at e

private theorem one (i j : Fin 3) (n : i ≠ j) (x : State (Fin 3)) (k : Fin 3) :
    (Width.single i j n).act x k = if k = j then x j ^^ x i else x k := by
  split
  · subst k
    exact hit (show (Width.single i j n).gate i j from ⟨rfl,rfl⟩) x
  exact keep (fun ⟨_,g⟩ => ‹k ≠ j› g.2) x

/-- The four-gate borrowed relay supplies the missing reverse CNOT.
Wire 2 is a fixed point of the permutation on every input. -/
theorem triangle_six :
    ∃ ls : List (Layer (Fin 3)), ls.length = 6 ∧
      (∀ L ∈ ls, ∀ i j, L.gate i j → arc i j) ∧
      ∀ x, applyLayers ls x = x ∘ Equiv.swap 0 1 := by
  let A := Width.single (0 : Fin 3) 1 (by decide)
  let B := Width.single (1 : Fin 3) 2 (by decide)
  let C := Width.single (2 : Fin 3) 0 (by decide)
  refine ⟨[A,B,C,B,C,A],rfl,?_,?_⟩
  · intro L h i j g
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases g with ⟨rfl,rfl⟩ <;>
      simp [arc]
  intro x
  funext i
  fin_cases i <;> simp [applyLayers,A,B,C,one,Equiv.swap_apply_def] <;>
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

end Q1Grover.Borrowed.Swap
