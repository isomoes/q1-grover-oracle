import Q1Grover.Penalty.Verify
import Q1Grover.Penalty.Rows
import Q1Grover.Penalty.Masks
import Q1Grover.Penalty.Ambient

namespace Q1Grover.Borrowed.Sharp.Penalty
open BorrowedExample (dataWires)

private theorem join {i : Nat} (u : batch i = true)
    (v : (outer.drop (i + 4)).all checkRow = true) :
    (outer.drop i).all checkRow = true := by
  rw [← List.drop_drop] at v
  have both : (((outer.drop i).take 4) ++ (outer.drop i).drop 4).all checkRow = true := by
    rw [List.all_append,Bool.and_eq_true]
    exact ⟨u,v⟩
  rwa [List.take_append_drop] at both

theorem checked : outer.all checkRow = true := by
  have tail : (outer.drop 81).all checkRow = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]
    rfl
  have all := join b05 (join b09 (join b13 (join b17 (join b21 (join b25
    (join b29 (join b33 (join b37 (join b41 (join b45 (join b49 (join b53
      (join b57 (join b61 (join b65 (join b69 (join b73 (join b77 tail))))))))))))))))))
  have last := join (i := 1) next all
  have firstOne : (outer.take 1).all checkRow = true := by
    rw [show outer.take 1 = [outer[0]] by rfl,List.all_cons,first]
    rfl
  have both : (outer.take 1 ++ outer.drop 1).all checkRow = true := by
    rw [List.all_append,Bool.and_eq_true]
    exact ⟨firstOne,last⟩
  rwa [List.take_append_drop] at both

variable {W : Type} {e : Fin 5 → W}

/-- Count non-idle positions on the five designated wires only. The
ambient wire type need not be finite, even for the matching layers. -/
theorem local_bound (inj : Function.Injective e) {L U E V R : Layer W}
    (h : Diagonal e [L,U,E,V,R]) : 18 ≤ localCharge e [L,U,E,V,R] :=
  of_check checked inj h

variable [Fintype W]

theorem block_bound (inj : Function.Injective e) {L U E V R : Layer W}
    (h : Diagonal e [L,U,E,V,R]) : 18 ≤ charge (dataWires e) [L,U,E,V,R] :=
  (local_bound inj h).trans (localCharge_le inj _)

theorem penalty (inj : Function.Injective e) {L U E V R : Layer W}
    (h : Diagonal e [L,U,E,V,R]) :
    18 ≤ 2 * internal inj [L,U,E,V,R] + cross (dataWires e) [L,U,E,V,R] := by
  rw [← endpoint_eq inj]
  exact block_bound inj h

theorem lower {k : Nat} {L U E V R : Layer (Wires k)}
    (h : ∀ s, eval [L,U,E,V,R] s = goal s) :
    9*k ≤ L.cost + U.cost + E.cost + V.cost + R.cost :=
  sum_lower fun i => block_bound (fun _ _ eq => (disjoint eq).2) (diagonal h i)

/-- Arbitrary extra wires: in addition to the 18 endpoints per copy,
every endpoint on the complement must be paid for. -/
theorem ambient_bound {k : Nat} {f : Fin k → Fin 5 → W}
    (d : Copies.DisjointCopies f) {L U E V R : Layer W}
    (h : ∀ i, Diagonal (f i) [L,U,E,V,R]) :
    18*k + charge (outside f) [L,U,E,V,R] ≤
      2 * (L.cost + U.cost + E.cost + V.cost + R.cost) :=
  ambient_of_local d fun i => block_bound (fun _ _ eq => (d eq).2) (h i)

theorem ambient_tight {k : Nat} {f : Fin k → Fin 5 → W}
    (d : Copies.DisjointCopies f) {L U E V R : Layer W}
    (h : ∀ i, Diagonal (f i) [L,U,E,V,R])
    (cap : L.cost + U.cost + E.cost + V.cost + R.cost ≤ 9*k) :
    (∀ i, charge (dataWires (f i)) [L,U,E,V,R] = 18) ∧
    (∀ A ∈ [L,U,E,V,R], ∀ w, outside f w → A.Idle w) :=
  tight_of_local d (fun i => block_bound (fun _ _ eq => (d eq).2) (h i)) cap

theorem ambient_cost {k : Nat} {f : Fin k → Fin 5 → W} (d : Copies.DisjointCopies f)
    (g : Nat) :
    (∃ L U E V R : Layer W, (∀ i, Diagonal (f i) [L,U,E,V,R]) ∧
      (∀ s w, outside f w → eval [L,U,E,V,R] s w = s w) ∧
      L.cost + U.cost + E.cost + V.cost + R.cost ≤ g) ↔ 9*k ≤ g := by
  constructor
  · rintro ⟨L,U,E,V,R,h,_,le⟩
    have := ambient_bound d h
    omega
  intro le
  obtain ⟨L,U,E,V,R,h,fixed,c⟩ := ambient_upper d
  exact ⟨L,U,E,V,R,h,fixed,c.le.trans le⟩

theorem five_cost (k g : Nat) :
    (∃ L U E V R : Layer (Wires k), (∀ s, eval [L,U,E,V,R] s = goal s) ∧
      L.cost + U.cost + E.cost + V.cost + R.cost ≤ g) ↔ 9*k ≤ g := by
  constructor
  · rintro ⟨L,U,E,V,R,h,le⟩
    exact (lower h).trans le
  intro le
  obtain ⟨L,U,E,V,R,h,c,_⟩ := upper k
  exact ⟨L,U,E,V,R,h,c.le.trans le⟩

end Q1Grover.Borrowed.Sharp.Penalty
