import Migration.EnergyInput

/-! Piecewise evaluation of integer rows. Spatial offsets within
one list chunk keep the intermediate packed integers short. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
set_option maxHeartbeats 1200000

def plus (a b : Code) : Code := (a.1+b.1,a.2+b.2)
def starCode (a : Code) : Code := (a.1,-a.2)
def move (n : ℕ) (a : Code) : Code := (a.1 <<< (320*n), a.2 <<< (320*n))

def col (f : Mode) (x : Raw) : Code :=
  plus (move (5400+x.space) (f x)) (move (5400-x.space) (starCode (f x)))

def written (f : Mode) : List Raw → Code
  | [] => (0,0)
  | a::l => plus (col f a) (written f l)

def sides (lo hi : ℕ) (f : Mode) : List Raw → Code × Code
  | [] => ((0,0),(0,0))
  | a::l =>
      let p := sides lo hi f l
      (plus (move (a.space-lo) (f a)) p.1,
       plus (move (hi-a.space) (starCode (f a))) p.2)

def stitch (lo hi : ℕ) (p : Code × Code) : Code :=
  plus (move (5400+lo) p.1) (move (5400-hi) p.2)

def covers (lo hi : ℕ) (l : List Raw) :=
  l.all fun a => decide (lo≤a.space ∧ a.space≤hi ∧ hi≤5400)

def chunk (f : Mode) (l : List Raw) : Code :=
  let lo := (l.head?.map Raw.space).getD 0
  let hi := (l.getLast?.map Raw.space).getD 0
  if covers lo hi l then stitch lo hi (sides lo hi f l) else written f l

def combine (f : Mode) : List (List Raw) → Code
  | [] => (0,0)
  | p::ps => plus (chunk f p) (combine f ps)

def inBounds (j : ℕ) (ll : List (List Raw)) : Bool :=
  ll.all fun l => l.all fun a => decide (a.time=j ∧ a.space≤5400)

def testColumn (j : ℕ) (f : Mode) (ll : List (List Raw)) (z : Code) : Prop :=
  inBounds j ll = true ∧ combine f ll = z

instance (j : ℕ) (f : Mode) (ll : List (List Raw)) (z : Code) :
    Decidable (testColumn j f ll z) := by unfold testColumn; infer_instance

theorem move_add (n : ℕ) (a b : Code) :
    move n (plus a b) = plus (move n a) (move n b) := by
  simp [move,plus,Int.shiftLeft_eq,add_mul]

theorem move_twice (n m : ℕ) (a : Code) :
    move n (move m a) = move (n+m) a := by
  simp only [move,Int.shiftLeft_eq,mul_assoc,←pow_add,←Nat.left_distrib,Nat.add_comm m n]

theorem stitch_eq (lo hi : ℕ) (f : Mode) (l : List Raw)
    (h : covers lo hi l=true) : stitch lo hi (sides lo hi f l)=written f l := by
  induction l with
  | nil => simp [stitch,sides,written,move,plus,Int.shiftLeft_eq]
  | cons a l ih =>
    rw [covers,List.all_cons] at h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,y,z⟩ := of_decide_eq_true u
    rw [written,←ih v,col,sides,stitch,move_add,move_add,move_twice,move_twice,
      show 5400+lo+(a.space-lo)=5400+a.space by omega,
      show 5400-hi+(hi-a.space)=5400-a.space by omega]
    simp only [stitch,plus]
    exact Prod.ext (add_add_add_comm ..) (add_add_add_comm ..)

theorem chunk_eq (f : Mode) (l : List Raw) : chunk f l = written f l := by
  unfold chunk
  dsimp only
  split
  · exact stitch_eq _ _ _ _ ‹_›
  · rfl

theorem written_append (f : Mode) (l r : List Raw) :
    written f (l++r)=plus (written f l) (written f r) := by
  induction l with
  | nil => simp [plus,written]
  | cons a l ih => simp only [List.cons_append,written,ih,plus,add_assoc]

theorem combine_eq (f : Mode) (ll : List (List Raw)) :
    combine f ll = written f ll.flatten := by
  induction ll with
  | nil => rfl
  | cons l ll ih => rw [combine,chunk_eq,ih,List.flatten_cons,written_append]

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.combine_eq
