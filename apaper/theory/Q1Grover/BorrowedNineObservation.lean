import Q1Grover.BorrowedNineObservationMask
import Q1Grover.BorrowedProbeObservation

namespace Q1Grover.Borrowed.Nine

variable {W : Type} {e : I → W} {L U V R : Layer W}

theorem observe (inj : Function.Injective e)
    (h : ∀ s, run L U V R s ∘ e = target (s ∘ e))
    (pres : ∀ t, Clean (Probe.inside e) t → Clean (Probe.inside e) (run L U V R t)) :
    Probe.Observation board e L U V R :=
  Probe.observe model inj h pres

end Q1Grover.Borrowed.Nine
