import Q1Grover.BorrowedProbeBlock

/-! Enumerate the last matching conditionally on the first one. The
candidate list at each position is checked against the independent
domains, so it may contain extra pairs and need not come from a solver. -/
namespace Q1Grover.Borrowed.Probe

abbrev Options (n : Nat) := Fin n → List (Port n × Port n)
variable {n : Nat} {W : Type} {e : Fin n → W} {L U V R : Layer W}
  {b z : Board n} {l r : Profile n} {u v : Domains n} {a : Options n}

def options (xs : List (List (Int × Int))) : Options n :=
  fun i => (entry [] xs i.val).map fun st => (decode st.1, decode st.2)

def checkOptions (b : Board n) (u v : Domains n) (a : Options n) : Bool :=
  sites.all fun i => (u i).all fun s => (v i).all fun t =>
    (a i).contains (s,t) || !pair b u v i s t

def successors (a : Options n) (l : Profile n) : Domains n :=
  fun i => ((a i).filter fun p => p.1 == l i).map Prod.snd

theorem fits_successors (ok : checkOptions b u v a = true)
    (obs : Local b e L U V R l r z) (fit : Fits u l ∧ Fits v r) :
    Fits (successors a l) r := by
  intro i
  have keep : pair b u v i (l i) (r i) = true := by
    rw [pair,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨support_of obs.left fit.1 i,support_of obs.right fit.2 i⟩,
      meet (covers_of obs.left fit.1 start i) (covers_of obs.right fit.2 b i)
        (obs.front i) (obs.back i)⟩
  have t := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ok i (List.mem_finRange i)) _ (fit.1 i)) _ (fit.2 i)
  have present : (l i, r i) ∈ a i := by simpa [keep] using t
  exact List.mem_map.mpr ⟨(l i, r i),List.mem_filter.mpr ⟨present,by simp⟩,rfl⟩

def dispatch (u : Domains n) (a : Options n) (test : Profile n → Profile n → Bool) : Bool :=
  (grow u sites).all fun x => (grow (successors a x) sites).all (test x)

theorem dispatch_of {test : Profile n → Profile n → Bool}
    (check : checkOptions b u v a = true) (ok : dispatch u a test = true)
    (obs : Local b e L U V R l r z) (fit : Fits u l ∧ Fits v r) : test l r = true :=
  List.all_eq_true.mp (List.all_eq_true.mp ok _ (grow_complete obs.left fit.1)) _
    (grow_complete obs.right (fits_successors check obs fit))

end Q1Grover.Borrowed.Probe
