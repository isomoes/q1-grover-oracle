import Q1Grover.BorrowedNineInner
import Q1Grover.BorrowedNineObservation
import Q1Grover.BorrowedNineCopies

/-! Unconditional sharpness of the width coefficient at n = 9k. The
finite part of the proof concerns a single nine-wire projection. It
is independent of the number of other wires and of the algorithm used
to discover the block. -/

namespace Q1Grover.Borrowed.Nine

open Layer
open Probe (inside)

theorem rigidity : Copies.Rigidity :=
  fun inj h pres => required inj (observe inj h pres)

variable {W : Type} {e : I → W} {L U V R : Layer W}

/-- Even with an arbitrary external circuit, each of the three consumed
lines is an isolated identity coordinate: both its row and its column
are fixed. The four gates using it are determined up to its label. -/
theorem isolated (inj : Function.Injective e)
    (out : ∀ s, run L U V R s ∘ e = target (s ∘ e))
    (pres : ∀ t, Clean (inside e) t → Clean (inside e) (run L U V R t)) :
    ∃ a : J → W, Function.Injective a ∧ ∀ i, ¬inside e (a i) ∧
      L.gate (e (x i)) (a i) ∧ U.gate (a i) (e (y i)) ∧
      V.gate (e (x i)) (a i) ∧ R.gate (a i) (e (y i)) ∧
      (∀ s, run L U V R s (a i) = s (a i)) ∧ run L U V R (pulse (a i)) = pulse (a i) := by
  have h := rigidity inj out pres
  apply Probe.isolated inj pres (x := x) (y := y) (p := p) (q := fun i => p (i+2))
    (fun _ _ eq => Fin.ext (congrArg (@Fin.val 9) eq))
  intro i
  have g := h.back (i+2)
  have next : ∀ j : J, nextY (j + 2) = y j := by decide
  rw [next] at g
  exact ⟨h.front i,g,h.forward i,h.reverse i⟩

open Copies (Wires goal)

theorem threshold {k : Nat} (pos : 0 < k) (b : Nat) :
    (∃ L U E V R : Layer (Wires k b), ∀ s, R.act (V.act (E.act (U.act (L.act s)))) = goal s) ∧
    ((∃ L U V R : Layer (Wires k b), ∀ s, run L U V R s = goal s) ↔ 3*k ≤ b) ∧
    ∀ U V R : Layer (Wires k b), ¬∀ s, run .empty U V R s = goal s :=
  Copies.threshold rigidity pos b

theorem optimal_cost {k b : Nat} (h : 3*k ≤ b) :
    (∃ L U V R : Layer (Wires k b), (∀ s, run L U V R s = goal s) ∧
      L.cost + U.cost + V.cost + R.cost = 24*k) ∧
    ∀ L U V R : Layer (Wires k b), (∀ s, run L U V R s = goal s) →
      24*k ≤ L.cost + U.cost + V.cost + R.cost :=
  Copies.optimal_cost rigidity h

end Q1Grover.Borrowed.Nine
