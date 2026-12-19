import Q1Grover.BorrowedNineModel
import Q1Grover.BorrowedProbeOuter

/-! Two sound reductions leave 14 candidates per outer layer.
The middle-cut test identifies a single outer pair. -/
namespace Q1Grover.Borrowed.Nine.Filter
open Probe Probe.Port

def sources (i : I) := free :: ((sites.filter (· != i)).map src)
def targets (i : I) := free :: ((sites.filter (· != i)).map dst)

def left₁ : Domains 9 := nine
  (sources 0) (sources 1) (sources 2)
  [src 7,src 1,free,dst 0,dst 2] [src 8,src 2,free,dst 0,dst 1] [src 6,src 0,free,dst 1,dst 2]
  [src 1,free,dst 0,dst 5] [src 2,free,dst 1,dst 3] [src 0,free,dst 2,dst 4]

def right₁ : Domains 9 := nine
  [src 8,src 5,src 3,free,dst 4,dst 6] [src 6,src 4,src 3,free,dst 5,dst 7]
  [src 7,src 5,src 4,free,dst 3,dst 8]
  (targets 3) (targets 4) (targets 5)
  [src 7,src 5,src 4,src 0,free] [src 8,src 5,src 3,src 1,free] [src 6,src 4,src 3,src 2,free]

def left₂ : Domains 9 := nine
  [src 6,src 4,src 3,free] [src 7,src 5,src 4,free] [src 8,src 5,src 3,free]
  [src 7,free,dst 0] [src 8,free,dst 1] [src 6,free,dst 2]
  [dst 0,dst 5] [dst 1,dst 3] [dst 2,dst 4]

def right₂ : Domains 9 := nine
  [src 3,free,dst 6] [src 4,free,dst 7] [src 5,free,dst 8]
  [free,dst 0,dst 1,dst 7,dst 8] [free,dst 1,dst 2,dst 6,dst 8] [free,dst 0,dst 2,dst 6,dst 7]
  [src 4,src 0] [src 5,src 1] [src 3,src 2]

def first : Profile 9 := nine free free free (src 7) (src 8) (src 6) (dst 5) (dst 3) (dst 4)
def last : Profile 9 := nine (dst 6) (dst 7) (dst 8) free free free (src 0) (src 1) (src 2)

set_option maxHeartbeats 8000000
theorem checked₁ : check board initial initial left₁ right₁ = true := by decide +kernel
theorem checked₂ : check board left₁ right₁ left₂ right₂ = true := by decide +kernel

theorem reduced : (grow left₂ sites).length = 14 ∧ (grow right₂ sites).length = 14 := by
  decide +kernel

theorem checked : testOuter 0 board first last left₂ right₂ = true := by decide +kernel

theorem outer {W : Type} {e : I → W} {L U V R : Layer W} {l r : Profile 9} {z : Board 9}
    (obs : Local board e L U V R l r z) : l = first ∧ r = last := by
  have fit := And.intro (initial_fits obs.left) (initial_fits obs.right)
  exact Probe.outer checked obs (shrink checked₂ obs (shrink checked₁ obs fit))

end Q1Grover.Borrowed.Nine.Filter
