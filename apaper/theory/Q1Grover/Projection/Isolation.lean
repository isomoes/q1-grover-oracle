import Q1Grover.Projection.Charge

/-! At equality the projected rows never mix blocks. In fact no gate
can cross a block boundary. The statement uses a common block labeling
on wires and columns, and requires the full endpoint rows to be local. -/
namespace Q1Grover.Borrowed.Projection
noncomputable section

variable {W K : Type} {e : W → K} {i j w : W} {a b c : K}
  {x y u v : W → State W} {p s t : State W} {L : Layer W} {ls : List (Layer W)}

def Here (e : W → K) (a : K) (s : State W) := ∀ i, e i ≠ a → s i = false

def LocalRows (e : W → K) (x : W → State W) := ∀ i, Here e (e i) (x i)

private def Pure (e : W → K) (p : State W) (x : W → State W) :=
  ∀ i, ∃ a, Here e a (project p (x i))

private theorem Here.proj (h : Here e a s) : Here e a (project p s) := by
  intro i ne
  simp [project,h i ne]

private theorem Here.plus (h : Here e a s) (k : Here e a t) : Here e a (addBits s t) := by
  intro i ne
  simp [addBits,h i ne,k i ne]

private theorem Here.unique (h : Here e a s) (k : Here e b s) (nz : s ≠ blank W) :
    a = b := by
  by_contra ne
  apply nz
  funext i
  by_cases hi : e i = a
  · exact k i (by rw [hi]; exact ne)
  exact h i hi

private theorem proj_add : project p (addBits s t) =
    addBits (project p s) (project p t) := by
  funext i
  cases h : p i <;> simp [project,addBits,h]

private theorem xor (g : L.gate i j) : advance L x j = addBits (x j) (x i) :=
  funext fun _ => Layer.hit g _

private theorem difference (g : L.gate i j) : x i = addBits (x j) (advance L x j) := by
  rw [xor g]
  funext k
  simp [addBits]

private theorem same_block (h : Here e a s) (k : Here e b t) (out : Here e c (addBits s t))
    (ns : s ≠ blank W) (nt : t ≠ blank W) : a = b := by
  by_contra ne
  have first : a = c := by
    by_contra ac
    apply ns
    funext i
    by_cases hi : e i = a
    · have eq := out i (by rw [hi]; exact ac)
      simpa [addBits,k i (by rw [hi]; exact ne)] using eq
    exact h i hi
  subst c
  apply nt
  funext i
  by_cases hi : e i = b
  · have off : e i ≠ a := by rw [hi]; exact Ne.symm ne
    simpa [addBits,h i off] using out i off
  exact k i hi

private def Novel (v : W → State W) (p : State W) (x y : W → State W) (w : W) :=
  (∃ i, project p (v i) = project p (y w)) ∧ project p (y w) ≠ blank W ∧
    ∀ j, project p (x j) ≠ project p (y w)

/-- A genuinely new value requires two nonzero arguments. If every
projection has a single block, the two arguments have the same block. -/
private theorem born (g : L.gate i j) (hv : LocalRows e v)
    (n : Novel v p x (advance L x) j) (h : Here e a (project p (x j)))
    (k : Here e b (project p (x i))) : a = b := by
  obtain ⟨l,eq⟩ := n.1
  have endRow := (hv l).proj (p := p)
  rw [eq,xor g,proj_add] at endRow
  apply same_block h k endRow
  · exact fun zero => n.2.2 i (copy g zero).symm
  intro zero
  apply n.2.2 j
  rw [xor g,proj_add,zero]
  funext r
  simp [addBits,blank]

private theorem forward (hv : LocalRows e v) (pure : Pure e p x)
    (head : ∀ ⦃i j⦄, L.gate i j → Charged u v p x (advance L x) j) :
    Pure e p (advance L x) := by
  intro w
  by_cases target : L.Target w
  · obtain ⟨i,g⟩ := target
    rcases head g with ⟨z,a,_⟩|⟨_,_,eq⟩|⟨⟨j,t⟩,_⟩
    · rw [copy g (by rw [a,z] : project p (x w) = blank W)]
      exact pure i
    · rw [eq]
      exact ⟨e w,(hv w).proj⟩
    rw [← t]
    exact ⟨e j,(hv j).proj⟩
  rw [unchanged target]
  exact pure w

/-- Once a zero-start row receives a foreign value, an unprojected
foreign component cannot disappear. A further write could only be a
novel value, and would have to retain the nonzero foreign projection. -/
private theorem trapped (hu : LocalRows e u) (hv : LocalRows e v)
    (zero : project p (u w) = blank W) (ne : a ≠ e w)
    (tight : Tight u v p ls x) (pure : Pure e p x)
    (bad : ¬Here e (e w) (x w)) (off : Here e a (project p (x w))) : False := by
  induction ls generalizing x with
  | nil =>
    change x = v at tight
    exact bad (tight.symm ▸ hv w)
  | cons M ls ih =>
    obtain ⟨head,tail⟩ := tight
    have next := forward hv pure head
    by_cases target : M.Target w
    · obtain ⟨i,g⟩ := target
      have n : Novel v p x (advance M x) w := by
        rcases head g with ⟨_,eq,_⟩|⟨nz,_⟩|t
        · exact (bad (eq.symm ▸ hu w)).elim
        · exact (nz zero).elim
        exact t
      obtain ⟨b,k⟩ := pure i
      obtain rfl := born g hv n off k
      have hold : Here e a (project p (advance M x w)) := by
        rw [xor g,proj_add]; exact off.plus k
      exact ih tail next (fun t => ne (hold.unique t.proj n.2.1)) hold
    exact ih tail next (by rw [unchanged target]; exact bad)
      (by rw [unchanged target]; exact off)

theorem Tight.isolated (h : Tight u v p ls u) (hu : LocalRows e u) (hv : LocalRows e v) :
    ∀ M ∈ ls, ∀ ⦃i j⦄, M.gate i j → e i = e j := by
  suffices ∀ (x : W → State W), Tight u v p ls x → LocalRows e x →
      ∀ M ∈ ls, ∀ ⦃i j⦄, M.gate i j → e i = e j from this u h hu
  clear h
  induction ls with
  | nil => simp
  | cons M ls ih =>
    intro x tight hx
    obtain ⟨head,tail⟩ := tight
    have pure : Pure e p x := fun i => ⟨e i,(hx i).proj⟩
    have localGate : ∀ ⦃i j⦄, M.gate i j → e i = e j := by
      intro i j g
      have localOut (diff : advance M x j ≠ x j)
          (out : Here e (e j) (advance M x j)) : e i = e j := by
        have ctrl : Here e (e j) (x i) := by
          rw [difference (x := x) g]; exact (hx j).plus out
        apply (hx i).unique ctrl
        intro zero
        apply diff
        rw [xor g,zero]
        funext r; simp [addBits,blank]
      rcases head g with ⟨z,eq,diff⟩|⟨_,diff,eq⟩|n
      · by_contra ne
        have bad : ¬Here e (e j) (advance M x j) :=
          fun out => ne (localOut (by rw [eq]; exact diff) out)
        apply trapped hu hv z ne tail (forward hv pure head) bad
        rw [copy g (by rw [eq,z] : project p (x j) = blank W)]
        exact (hx i).proj
      · exact localOut (fun a => diff (a.symm.trans eq)) (eq.symm ▸ hv j)
      exact (born g hv n (hx j).proj (hx i).proj).symm
    have next : LocalRows e (advance M x) := by
      intro j
      by_cases target : M.Target j
      · obtain ⟨i,g⟩ := target
        rw [xor g]
        exact (hx j).plus ((localGate g) ▸ hx i)
      rw [unchanged target]; exact hx j
    intro N mem
    rcases List.mem_cons.mp mem with rfl|t
    · exact localGate
    exact ih _ tail next N t

end
end Q1Grover.Borrowed.Projection
