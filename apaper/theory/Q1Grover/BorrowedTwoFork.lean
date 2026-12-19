import Q1Grover.BorrowedTwoForkBase

/-! Single-relay deletions inside a form with arbitrary other relays. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Width.Six

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W} {x y p z : W}

namespace ForkMove
open One (atom dropIdle joinIdle)

omit [Fintype W] in
private theorem triangle (xy : x ≠ y) (yp : y ≠ p) (xp : x ≠ p) (s : State W) :
    (single x p xp).act ((single x y xy).act ((single y p yp).act s)) =
    (single y p yp).act ((single x y xy).act s) := by
  funext i
  by_cases h : i = p
  · subst i
    simp [(atom xy).act,(atom yp).act,(atom xp).act,xp,xy,yp.symm]
  simp [(atom xy).act,(atom yp).act,(atom xp).act,h,yp,xp]

variable (t : Fork D L U V A B x y p)
include t

theorem Fork.pair (g : L.gate y p) : False := by
  have a := space t.xy (dropIdle y t.lx) (freed g).1
  have b := space (ne g) t.uy t.up
  apply t.no (Edit.add (drop y) a t.fx t.fy) (Edit.add keep b t.fy t.fp) keep
  · rw [addCost,addCost,delCost g]; omega
  intro s
  rw [join_act,join_act,peel g,← apartAct b,triangle,apartAct (space t.xy t.ux t.uy)]

theorem Fork.mate (d : Link L y z) (fz : Free D A B z) (uz : U.Idle z) (vz : V.Idle z) :
    False := by
  have a := space t.xp t.ux t.up
  have xz : x ≠ z := fun e => d.symm.active (e ▸ t.lx)
  have zp : z ≠ p := by
    rintro rfl
    exact d.elim (fun g => t.pair g) (fun g => t.swap.pair g)
  have hy := joinIdle (z := a) t.uy ((atom t.xp).idle t.xy.symm t.yp)
  have hz := joinIdle (z := a) uz ((atom t.xp).idle xz.symm zp)
  rcases d with g|g
  · -- Moving x→y ahead of y→z requires the correction x→z in V.
    have b := space t.xy (dropIdle y t.lx) (freed g).1
    have c := space (ne g) t.uy uz
    have j := space (ne g) hy hz
    have k := space xz t.vx vz
    apply t.no (Edit.add (drop y) b t.fx t.fy)
      (Edit.add (Edit.add keep a t.fx t.fp) j t.fy fz) (Edit.add keep k t.fx fz)
    · rw [addCost,addCost,addCost,addCost,delCost g]; omega
    intro s
    rw [join_act,apartAct k,slide t.fx fz,join_act,apartAct j,join_act,join_act,
      peel g,← apartAct c,(atom xz).slide (fun ⟨_,b⟩ => t.xp b.2)
        (fun ⟨_,b⟩ => xz b.1.symm),← apartAct c,← apartAct (space t.xy t.ux t.uy),
      ← triangle t.xy (ne g) xz,inv]
  have b := space t.xy (dropIdle z t.lx) (freed g).2
  have c := space (ne g) uz t.uy
  have j := space (ne g) hz hy
  apply t.no (Edit.add (drop z) b t.fx t.fy)
    (Edit.add (Edit.add keep a t.fx t.fp) j fz t.fy) keep
  · rw [addCost,addCost,addCost,delCost g]; omega
  intro s
  rw [join_act,apartAct j,join_act,join_act,peel g,← apartAct c,
    (atom t.xy).slide (fun ⟨_,b⟩ => t.xy b.2) (fun ⟨_,b⟩ => ne g b.1.symm),
    apartAct (space t.xy t.ux t.uy),apartAct c]

theorem Fork.shared (g : V.gate p y) : False := by
  have a := space (ne g) t.up t.uy
  have b := space t.xp (dropIdle p t.vx) (freed g).1
  apply t.no keep (Edit.add keep a t.fp t.fy) (Edit.add (drop p) b t.fx t.fp)
  · rw [addCost,addCost,delCost g]; omega
  intro s
  rw [peel' g,slide t.fp t.fy,(atom t.xp).slide
    (fun ⟨_,b⟩ => t.xy b.2) (fun ⟨_,b⟩ => t.xp b.1.symm),
    Small.shared (atom t.xp) (atom t.xy) (atom (ne g)),join_act,apartAct b,
    slide t.fx t.fp,join_act]

end ForkMove

variable (o : Optimal D L U V R A B) (f : Form D L U V R A B)
  (g : A.gate x y) (u : U.gate x p)
include o f g u

theorem fork_pair (a : Link L y p) : False := by
  have t := ForkMove.detach o f g u
  exact a.elim (fun b => t.pair b) (fun b => t.swap.pair b)

theorem fork_mate (d : Link L y z ∨ Link L p z) (uz : U.Idle z) (vz : V.Idle z) :
    False := by
  have m : Minimal D L U V R A B := Tight.minimal o.tight
  have r : Minimal D R V U L B A := Tight.minimal (Optimal.tight o.rev)
  have data {i} (h : Link L i z) : D z :=
    h.elim (fun a => (f.l a).2) (fun a => (f.l a).1)
  have free : ForkMove.Free D (del A x) B z :=
    ⟨d.elim data data,
      ⟨fun ⟨_,a⟩ => uz.1 (Minimal.occupiedA m f a.1),
       fun ⟨_,a⟩ => vz.2 (Minimal.occupiedB r f.rev a.1)⟩,
      ⟨fun ⟨_,b⟩ => vz.1 (Minimal.occupiedA r f.rev b),
       fun ⟨_,b⟩ => uz.2 (Minimal.occupiedB m f b)⟩⟩
  have t := ForkMove.detach o f g u
  exact d.elim (fun a => t.mate a free (One.dropIdle _ uz) vz)
    (fun a => t.swap.mate a free (One.dropIdle _ uz) vz)

theorem fork_shared (h : V.gate p y) : False :=
  (ForkMove.detach o f g u).shared h

end Q1Grover.Borrowed.Two
