import Q1Grover.BorrowedTrace

/-! Four-layer blocks with matching upper bounds and external witnesses. -/

namespace Q1Grover.Borrowed.Combine

variable {I J : Type}

structure Hard (F : State I → State I) (k : Nat) : Prop where
  zero : F (fun _ => false) = (fun _ => false)
  nontrivial : ∀ i, (∀ s, F s i = s i) → F (pulse i) = pulse i → False
  upper : ∃ L U V R : Layer (I ⊕ Fin k), ∀ s,
    run L U V R s = Sum.elim (F (s ∘ Sum.inl)) (s ∘ Sum.inr)
  lower : ∀ {W : Type} {e : I → W} {L U V R : Layer W}, Function.Injective e →
    (∀ s, run L U V R s ∘ e = F (s ∘ e)) →
    (∀ t, Clean (fun w => ∃ j, e j = w) t →
      Clean (fun w => ∃ j, e j = w) (run L U V R t)) →
    ∃ a : Fin k → W, Function.Injective a ∧ ∀ i,
      (¬∃ j, e j = a i) ∧ (∃ j, L.gate (e j) (a i) ∨ L.gate (a i) (e j)) ∧
      (∀ s, run L U V R s (a i) = s (a i)) ∧ run L U V R (pulse (a i)) = pulse (a i)

def tensor (F : State I → State I) (G : State J → State J) (s : State (I ⊕ J)) :=
  Sum.elim (F (s ∘ Sum.inl)) (G (s ∘ Sum.inr))

end Q1Grover.Borrowed.Combine
