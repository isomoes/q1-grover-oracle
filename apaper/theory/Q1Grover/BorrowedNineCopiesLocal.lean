import Q1Grover.BorrowedNineCopiesLower

/-! The two single-block gate tables. Check the Boolean identities on
arbitrary symbols, including all three uninitialized workspace bits. -/
namespace Q1Grover.Borrowed.Nine.Copies

open BorrowedExample (stepBit as_relation)

def first (n : Nat) [NeZero n] : BorrowedExample.Layer n := [(5,6),(3,7),(4,8)]
def second (n : Nat) [NeZero n] : BorrowedExample.Layer n := [(0,6),(1,7),(2,8)]
def third (n : Nat) [NeZero n] : BorrowedExample.Layer n := [(6,4),(7,5),(8,3)]
def fourth (n : Nat) [NeZero n] : BorrowedExample.Layer n := [(6,0),(7,1),(8,2)]
def direct : BorrowedExample.Layer 9 := [(0,3),(1,4),(2,5)]
def put : BorrowedExample.Layer 12 := [(0,9),(1,10),(2,11)]
def send : BorrowedExample.Layer 12 := [(9,3),(10,4),(11,5)]

def partner (s : State I) : State J := fun i => s (p i) ^^ s (prevY i) ^^ s (x i)

def rows (s : State I) (z : State J) : State I :=
  nine (s 0 ^^ partner s 0) (s 1 ^^ partner s 1) (s 2 ^^ partner s 2)
    (z 0 ^^ partner s 2) (z 1 ^^ partner s 0) (z 2 ^^ partner s 1)
    (partner s 0) (partner s 1) (partner s 2)

def middle (s : State I) : State J := fun i => s (y i) ^^ s (x i)

theorem rows_eq (s : State I) : rows s (middle s) = target s := by
  funext j
  fin_cases j <;> simp [rows,middle,partner,target,nine,x,y,p,prevY,
    Bool.xor_comm,Bool.xor_left_comm]
  cases s 0 <;> cases s 1 <;> cases s 4 <;> cases s 5 <;> cases s 6 <;> rfl

theorem local_five : ∃ L U E V R : Layer I, ∀ s,
    R.act (V.act (E.act (U.act (L.act s)))) = target s := by
  obtain ⟨L,_,l⟩ := as_relation (first 9) (by decide)
  obtain ⟨U,_,u⟩ := as_relation (second 9) (by decide)
  obtain ⟨E,_,e⟩ := as_relation direct (by decide)
  obtain ⟨V,_,v⟩ := as_relation (third 9) (by decide)
  obtain ⟨R,_,r⟩ := as_relation (fourth 9) (by decide)
  refine ⟨L,U,E,V,R,?_⟩
  intro s
  rw [r,v,e,u,l,← rows_eq]
  funext j
  fin_cases j <;> rfl

def extend (s : State I) (t : State J) : State (Fin 12) :=
  fun i => if h : i.val < 9 then s ⟨i.val,h⟩ else t ⟨i.val - 9,by omega⟩

theorem table_layer (l : BorrowedExample.Layer 12) (m : BorrowedExample.Matching l)
    (c : l.toFinset.card = 6) :
    ∃ A : Layer (Fin 12), A.cost = 6 ∧ ∀ s, A.act s = stepBit s l := by
  obtain ⟨A,g,act⟩ := as_relation l m
  have eq : A.edges = l.toFinset := by
    ext e
    simp [g]
  exact ⟨A,by rw [Layer.cost,eq,c],act⟩

set_option maxHeartbeats 1000000 in
theorem local_four : ∃ L U V R : Layer (Fin 12),
    L.cost = 6 ∧ U.cost = 6 ∧ V.cost = 6 ∧ R.cost = 6 ∧
    ∀ s t, run L U V R (extend s t) = extend (target s) t := by
  obtain ⟨L,cl,l⟩ := table_layer (first 12 ++ put) (by decide) (by decide)
  obtain ⟨U,cu,u⟩ := table_layer (second 12 ++ send) (by decide) (by decide)
  obtain ⟨V,cv,v⟩ := table_layer (third 12 ++ put) (by decide) (by decide)
  obtain ⟨R,cr,r⟩ := table_layer (fourth 12 ++ send) (by decide) (by decide)
  refine ⟨L,U,V,R,cl,cu,cv,cr,?_⟩
  intro s t
  rw [run,r,v,u,l,← rows_eq]
  let a : State J := fun i => t i ^^ s (x i)
  let z : State J := fun i => a i ^^ s (x i)
  let out : State I := nine (s 0 ^^ partner s 0) (s 1 ^^ partner s 1) (s 2 ^^ partner s 2)
    (s 3 ^^ a 0 ^^ partner s 2 ^^ z 0) (s 4 ^^ a 1 ^^ partner s 0 ^^ z 1)
    (s 5 ^^ a 2 ^^ partner s 1 ^^ z 2) (partner s 0) (partner s 1) (partner s 2)
  trans extend out z
  · funext j
    fin_cases j <;> rfl
  have hz : z = t := by funext i; simp [z,a]
  have ho : out = rows s (middle s) := by
    funext j
    fin_cases j <;> simp [out,rows,middle,nine,hz,a,x,y,Bool.xor_comm]
  rw [ho,hz]

end Q1Grover.Borrowed.Nine.Copies
