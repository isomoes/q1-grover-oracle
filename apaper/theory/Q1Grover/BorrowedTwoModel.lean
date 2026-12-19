import Q1Grover.BorrowedOptimal

/-! A minimum-width realisation under a cost cap, its symmetries and
the overlap count needed at the second threshold. -/
namespace Q1Grover.Borrowed.Two
open Width Layer GateBound Ambient Classical Width.Six

variable {W : Type} [Fintype W] {D : W → Prop} {L U V R A B : Layer W}

omit [Fintype W] in
theorem idleDual {i : W} : L.dual.Idle i ↔ L.Idle i := and_comm

theorem busyDual (M : Layer W) : busy M.dual = busy M := by
  ext i
  rw [mem_busy,mem_busy,idleDual]

theorem costDual (M : Layer W) : M.dual.cost = M.cost := by
  have eq := congrArg Finset.card (busyDual M)
  rw [busy_card,busy_card] at eq
  omega

omit [Fintype W] in
private theorem onlyDual (h : Only D L) : Only D L.dual := fun _ _ g => (h g).symm

omit [Fintype W] in
private theorem slotDual (s : Slot U A B) : Slot U.dual B.dual A.dual :=
  ⟨fun _ _ g => ⟨(s.right g).2,idleDual.mpr (s.right g).1⟩,
   fun _ _ g => ⟨idleDual.mpr (s.left g).2,(s.left g).1⟩⟩

omit [Fintype W] in
theorem flipForm (f : Form D L U V R A B) :
    Form D L.dual U.dual V.dual R.dual B.dual A.dual := by
  exact ⟨onlyDual f.l,onlyDual f.u,onlyDual f.v,onlyDual f.r,onlyDual f.b,onlyDual f.a,
    fun _ _ _ g h => f.ab h g,fun _ _ _ g h => f.ba h g,
    fun _ _ g => ⟨idleDual.mpr (f.outerB g).2,idleDual.mpr (f.outerB g).1⟩,
    fun _ _ g => ⟨idleDual.mpr (f.outerA g).2,idleDual.mpr (f.outerA g).1⟩,
    slotDual f.front,slotDual f.back⟩

omit [Fintype W] in
private theorem dualEval (a : Form D L U V R A B) {f : State W → Bool} (hf : LinearBit f) :
    full R.dual V.dual U.dual L.dual A.dual B.dual (f ∘ pulse) =
      (f ∘ full L U V R A B) ∘ pulse := by
  rw [full,run,dual_coeff R hf,dual_coeff V (hf.pre _),dual_coeff A ((hf.pre _).pre _),
    dual_coeff B (((hf.pre _).pre _).pre _),
    dual_coeff U ((((hf.pre _).pre _).pre _).pre _),
    dual_coeff L (((((hf.pre _).pre _).pre _).pre _).pre _)]
  funext i
  simp only [Function.comp_apply,full,run,commute a.ab a.ba]

private theorem transposeEq {X Y Z T P Q : Layer W}
    (a : Form D L U V R A B) (b : Form D X Y Z T P Q)
    (eq : full L U V R A B = full X Y Z T P Q) :
    full R.dual V.dual U.dual L.dual A.dual B.dual =
      full T.dual Z.dual Y.dual X.dual P.dual Q.dual := by
  funext s
  obtain ⟨f,hf,rfl,_⟩ := outside_form (D := fun _ => False) s (by simp)
  rw [dualEval a hf,dualEval b hf,eq]

theorem Optimal.dual (h : Optimal D L U V R A B) (a : Form D L U V R A B) :
    Optimal D L.dual U.dual V.dual R.dual B.dual A.dual := by
  intro X Y Z T P Q f eq c
  have cost := h.rev (flipForm f).rev (transposeEq (flipForm a) f eq) (by
    simp only [costDual] at c ⊢
    omega)
  simp only [costDual] at cost ⊢
  omega

/-- Count each repeated data position once per occurrence after the first. -/
def Overlap (L U V R : Layer W) (c : Nat) : Prop :=
  c ≤ (busy U ∩ busy V).card + (busy L ∩ (busy U ∪ busy V)).card +
    (busy R ∩ (busy L ∪ (busy U ∪ busy V))).card

theorem overlap_iff (L U V R : Layer W) (c : Nat) :
    Overlap L U V R c ↔ (busy R ∪ (busy L ∪ (busy U ∪ busy V))).card + c ≤
      2*(L.cost+U.cost+V.cost+R.cost) := by
  have a := Finset.card_union_add_card_inter (busy U) (busy V)
  have b := Finset.card_union_add_card_inter (busy L) (busy U ∪ busy V)
  have d := Finset.card_union_add_card_inter (busy R) (busy L ∪ (busy U ∪ busy V))
  simp only [busy_card] at a b d
  unfold Overlap
  omega

theorem Overlap.rev {c : Nat} (h : Overlap L U V R c) : Overlap R V U L c := by
  rw [overlap_iff] at h ⊢
  have eq : busy L ∪ (busy R ∪ (busy V ∪ busy U)) = busy R ∪ (busy L ∪ (busy U ∪ busy V)) :=
    by ac_rfl
  rw [eq]
  omega

theorem Overlap.dual {c : Nat} (h : Overlap L.dual U.dual V.dual R.dual c) :
    Overlap L U V R c := by
  simpa only [Overlap,busyDual] using h

private theorem covered {c : Nat} (h : Overlap L U V R c)
    (all : ∀ t, D t → ¬(L.Idle t ∧ U.Idle t ∧ V.Idle t ∧ R.Idle t)) :
    dataCount D + c ≤ 2 * (L.cost + U.cost + V.cost + R.cost) := by
  have sub : Finset.univ.filter D ⊆ busy R ∪ (busy L ∪ (busy U ∪ busy V)) := by
    intro t ht
    by_contra miss
    simp only [Finset.mem_union,mem_busy,not_or,not_not] at miss
    exact all t (Finset.mem_filter.mp ht).2 ⟨miss.2.1,miss.2.2.1,miss.2.2.2,miss.1⟩
  exact (Nat.add_le_add_right (Finset.card_le_card sub) c).trans ((overlap_iff _ _ _ _ _).mp h)

/-- The active data wires are precisely those covered by the four ordinary
matchings: both endpoints of each remaining relay occur there as well. -/
theorem lower_of_overlap {n g c : Nat} {F : State (Fin n) → State (Fin n)}
    (h : FourCost F 2 g) (no : ¬FourCost F 1 g)
    (count : ∀ {L U V R A B : Layer (Fin n ⊕ Fin 2)}, Optimal data L U V R A B →
      Form data L U V R A B → A.cost + B.cost = 2 → Overlap L U V R c) :
    n + (16+c) ≤ 2*g := by
  obtain ⟨L,U,V,R,act,cost⟩ := h
  obtain ⟨rest,ind,eq,_⟩ := contract act
  have wires : borrowedCount (@data n 2) = 2 := by
    have a : dataCount (@data n 2) + borrowedCount (@data n 2) = Fintype.card (Fin n ⊕ Fin 2) :=
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) data).trans Finset.card_univ
    rw [count_data,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at a
    omega
  have lower {X Y Z T : Layer (Fin n ⊕ Fin 2)} (same : run X Y Z T = run L U V R)
      (a : X.cost + Y.cost + Z.cost + T.cost ≤ g) :
      2 ≤ (usedBorrowed data X Y Z T).card := by
    by_contra bad
    exact no (pack_cost (D := data) Sum.inl_injective (fun _ => Iff.rfl)
      (same.symm ▸ rest) (by rw [same]; exact eq) a (by omega))
  obtain ⟨A,B,e,same,_,_,le⟩ := Expansion.reexpand_cost rest ind
  have width := lower same (le.trans cost)
  rw [e.width] at width
  have size := le_antisymm (e.capacity.trans_eq wires) width
  have cap := le.trans cost
  rw [e.gate_count] at cap
  have f := ofExpansion e
  have action := (funext e.correct).symm.trans same
  let P := L.restrict data
  let Q := (U.diff V).restrict data
  let S := (V.diff U).restrict data
  let T := R.restrict data
  change P.cost + Q.cost + S.cost + T.cost + _ ≤ g at cap
  have m : Optimal data P Q S T A B := by
    intro X Y Z H C D form a sum
    by_contra bad
    let p := form.allocate ((Nat.le_of_not_ge bad).trans e.capacity)
    have b := lower ((funext p.correct).trans (a.symm.trans action))
      (by rw [p.gate_count]; omega)
    rw [p.width] at b
    omega
  have bound := covered (D := data) (count m f size) (by
    rintro t ht ⟨l,u,v,r⟩
    have g1 : Minimal data P Q S T A B := Tight.minimal m.tight
    have g2 : Minimal data T S Q P B A := Tight.minimal (Optimal.tight m.rev)
    have idle : P.Idle t ∧ Q.Idle t ∧ S.Idle t ∧ T.Idle t ∧ A.Idle t ∧ B.Idle t :=
      ⟨l,u,v,r,⟨fun ⟨_,a⟩ => u.1 (Minimal.occupiedA g1 f a),
        fun ⟨_,a⟩ => v.2 (Minimal.occupiedB g2 f.rev a)⟩,
        ⟨fun ⟨_,b⟩ => v.1 (Minimal.occupiedA g2 f.rev b),
          fun ⟨_,b⟩ => u.2 (Minimal.occupiedB g1 f b)⟩⟩
    obtain ⟨_,_,_,_,a,w,b⟩ := idle_reduce_cost f ht idle (by omega) e.capacity
    have := lower ((funext a).trans action) (b.trans_le cap)
    omega)
  rw [count_data] at bound
  omega

end Q1Grover.Borrowed.Two
