import Q1Grover.Projection.Isolation
import Q1Grover.Projection.Family

/-! Every circuit meeting a projected lower bound respects every block
decomposition of its final map. This includes arbitrary-depth optima in
the family of first four-layer savings. -/
namespace Q1Grover.Borrowed.Projection
open Minimum DirectSum Tradeoff
noncomputable section

variable {W K : Type} {F G : State W → State W} {e : W → K}
  {ls : List (Layer W)} {m k b : Nat}

def ByBlock (e : W → K) (F : State W → State W) :=
  ∀ (x y : State W) i, (∀ j, e j = e i → x j = y j) → F x i = F y i

private theorem local_pulse (e : W → K) : LocalRows e pulse :=
  fun _ _ ne => pulse_ne fun h => ne (congrArg e h.symm)

private theorem local_inverse [Fintype W] (block : ByBlock e F)
    (inv : Function.LeftInverse G F) (zero : G (blank W) = blank W) :
    LocalRows e (G ∘ pulse) := by
  classical
  have onto := Finite.surjective_of_injective inv.injective
  have rev (s) : F (G s) = s := by
    obtain ⟨s,rfl⟩ := onto s
    rw [inv _]
  have fz := rev (blank W)
  rw [zero] at fz
  intro w
  let x : State W := fun i => if e i = e w then G (pulse w) i else false
  have fx : F x = pulse w := by
    funext i
    by_cases hi : e i = e w
    · exact (block x (G (pulse w)) i (fun j h => by simp [x,h,hi])).trans
        (congrFun (rev _) _)
    refine (block x (blank W) i (fun j h => by simp [x,h,hi,blank])).trans ?_
    rw [fz,local_pulse e w i hi]
  have eq : G (pulse w) = x := (congrArg G fx.symm).trans (inv _)
  intro i hi
  rw [Function.comp_apply,eq]
  simp [x,hi]

theorem Bound.isolated [Fintype W] (h : Bound F m) (block : ByBlock e F)
    (act : ∀ s, applyLayers ls s = F s) (cost : price ls ≤ m) :
    ∀ L ∈ ls, ∀ ⦃i j⦄, L.gate i j → e i = e j := by
  obtain ⟨G,inv,zero,A,T,fa,ft,p,a,z,h,rfl⟩ := h
  have eq : price (ls.map Layer.dual) = price ls := by
    simp [price,List.map_map,Function.comp_def,Two.costDual]
  have sat := h.tight (inverse_rows inv act) (eq.le.trans cost)
  have localGate := sat.isolated (local_pulse e) (local_inverse block inv zero)
  intro L mem i j g
  exact (localGate L.dual (List.mem_map.mpr ⟨L,mem,rfl⟩)
    (show L.dual.gate j i from g)).symm

def Inside (L : Layer ((Fin k × W) ⊕ Fin b)) :=
  ∀ ⦃i j⦄, L.gate i j → ∃ t : Fin k, ∃ u v : W, i = .inl (t,u) ∧ j = .inl (t,v)

/-- The additional identity positions are each treated as a singleton
block, so no gate can touch one, even as a control. -/
theorem Bound.optimal [Fintype W] (h : Bound F m)
    {ls : List (Layer ((Fin k × W) ⊕ Fin b))}
    (act : ∀ s, applyLayers ls s = Sum.elim (copies k F (s ∘ Sum.inl)) (s ∘ Sum.inr))
    (cost : price ls ≤ k*m) : ∀ L ∈ ls, Inside L := by
  let e : (Fin k × W) ⊕ Fin b → Fin k ⊕ Fin b := Sum.map Prod.fst id
  have block : ByBlock e (Combine.tensor (copies k F) (id : State (Fin b) → State (Fin b))) := by
    rintro x y (⟨i,j⟩|a) agree
    · exact congrFun (congrArg F (show (fun u => x (.inl (i,u))) =
        (fun u => y (.inl (i,u))) from funext fun u => agree _ rfl)) j
    exact agree _ rfl
  have iso := ((h.repeat k).extend (Fin b)).isolated block (ls := ls) act cost
  intro L hl i j g
  have eq := iso L hl g
  rcases i with ⟨i,u⟩|i <;> rcases j with ⟨j,v⟩|j
  · obtain rfl : i = j := Sum.inl.inj eq
    exact ⟨i,u,v,rfl,rfl⟩
  · exact nomatch eq
  · exact nomatch eq
  exact (Layer.ne g (congrArg Sum.inr (Sum.inr.inj eq : i = j))).elim

theorem rigid_family {n : Nat} (hn : 8 ≤ n) :
    ∃ F : State (Fin n) → State (Fin n), Gap F (firstCost n) ∧
      (∀ k b d g, Feasible (copies k F) b d g ↔
        k = 0 ∨ (d = 4 ∧ k*(firstCost n+1) - min k b ≤ g) ∨
          (5 ≤ d ∧ k*(firstCost n-3) ≤ g)) ∧
      ∀ k b (ls : List (Layer ((Fin k × Fin n) ⊕ Fin b))),
        (∀ s, applyLayers ls s = Sum.elim (copies k F (s ∘ Sum.inl)) (s ∘ Sum.inr)) →
        price ls ≤ k*(firstCost n-3) → ∀ L ∈ ls, Inside L := by
  obtain ⟨F,h,p⟩ := family hn
  exact ⟨F,h.gap,full_curve h p,fun _ _ _ act cost => p.optimal act cost⟩

end
end Q1Grover.Borrowed.Projection
