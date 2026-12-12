import Migration.FourierEarly000Angle

/-! Linear-time integer scans of ordered pieces of the archived coefficients. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments

def cost2 (x y : ℤ) : ℕ :=
  2*(x.natAbs+y.natAbs) - min x.natAbs y.natAbs

def nearest (x : ℤ) : ℤ :=
  if x < 0 then -(((-x+2^44)/2^45):ℤ) else (x+2^44)/2^45

def active (a : Raw) : Bool := decide (a.time=0 ∧ a.space≤500)
def rise (a : Raw) : ℤ := -((a.space:ℤ)*a.im)
def run (a : Raw) : ℤ := (a.space:ℤ)*a.re
def pr (a : Raw) : ℤ := if active a then nearest (rise a) else 0
def pi (a : Raw) : ℤ := if active a then nearest (run a) else 0

structure Count where
  v : ℕ
  w : ℕ
  j : ℕ
  f : ℕ
  vm : ℕ
  fm : ℕ
  w0 : ℕ
  wt : ℕ
  gap : ℕ
  p : ℕ
  pm : ℕ
deriving DecidableEq

def nilCount : Count := ⟨0,0,0,0,0,0,0,0,0,0,0⟩

def Count.join (s t : Count) : Count :=
  ⟨s.v+t.v,s.w+t.w,s.j+t.j,s.f+t.f,max s.vm t.vm,max s.fm t.fm,
   s.w0+t.w0,s.wt+t.wt,s.gap+t.gap,s.p+t.p,max s.pm t.pm⟩

def countOne (a : Raw) : Count :=
  let c := cost2 a.re a.im
  let n := a.space
  let v := n*c
  let w := n^2*c
  let j := n^3*c
  let f := n^4*c
  let w0 := if a.time=0 then 2*n^4*(a.re.natAbs^2+a.im.natAbs^2) else 0
  let wt := if a.time=0 then 0 else w
  let d := if active a then cost2 (rise a-2^45*pr a) (run a-2^45*pi a) else v
  let p := if active a then cost2 (pr a) (pi a) else 0
  ⟨v,w,j,f,v,f,w0,wt,d,p,p⟩

def count : List Raw → Count
  | [] => nilCount
  | a::l => (countOne a).join (count l)

theorem count_append (l r : List Raw) : count (l++r)=(count l).join (count r) := by
  induction l with
  | nil =>
    rw [List.nil_append,count]
    cases count r
    simp [nilCount,Count.join]
  | cons a l ih =>
    simp only [List.cons_append,count,ih,Count.join,add_assoc,max_assoc]

def ordered (hi : ℕ) : ℕ → List Raw → Bool
  | _, [] => true
  | lo, a::l => decide (lo≤a.space ∧ a.space<hi) && ordered hi (a.space+1) l

structure Band (lo hi : ℕ) (l : List Raw) : Prop where
  inside : ∀a∈l, lo≤a.space ∧ a.space<hi
  sorted : List.Pairwise (fun a b : Raw => a.space<b.space) l

theorem ordered_ok {hi lo : ℕ} {l : List Raw} (h : ordered hi lo l=true) : Band lo hi l := by
  induction l generalizing lo with
  | nil => exact ⟨by simp,by simp⟩
  | cons a l ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    have s := ih h.2
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with e|e
      · exact e.symm ▸ h.1
      · have := s.inside b e
        omega
    · exact List.pairwise_cons.mpr ⟨fun b hb => (s.inside b hb).1,s.sorted⟩

theorem Band.join {l r : List Raw} {lo mid hi : ℕ}
    (left : Band lo mid l) (right : Band mid hi r)
    (a : lo≤mid) (b : mid≤hi) : Band lo hi (l++r) := by
  constructor
  · intro u hu
    rcases List.mem_append.mp hu with e|e
    · have := left.inside u e
      omega
    · have := right.inside u e
      omega
  · exact List.pairwise_append.mpr ⟨left.sorted,right.sorted,fun u hu v hv =>
      lt_of_lt_of_le (left.inside u hu).2 (right.inside v hv).1⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.count_append
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.Band.join
