import Migration.ReferenceSlopeBounds
import Migration.CrossRawSpatialClock

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch
open MigrationGeometry.RestartDuhamel.ExactInitial

abbrev JetMode := MigrationGeometry.RestartDuhamel.ExactInitial.Mode

def modeValue (a : JetMode) (x : ℝ) :=
  (a.2.1:ℝ)*Real.cos (a.1*x)+(a.2.2:ℝ)*Real.sin (a.1*x)

theorem series_cons' (a : JetMode) (as : List JetMode) (x : ℝ) :
    series (a::as) x=modeValue a x+series as x := by simp [series,modeValue]

def scaleMode (z : ℤ) (a : JetMode) : JetMode := (a.1,z*a.2.1,z*a.2.2)
def scaled (z : ℤ) (l : List JetMode) := l.map (scaleMode z)

theorem scaled_value (z : ℤ) (l : List JetMode) (x : ℝ) :
    series (scaled z l) x=(z:ℝ)*series l x := by
  induction l with
  | nil=>simp [scaled,series]
  | cons a l ih=>
    change series (scaleMode z a::scaled z l) x=_
    rw [series_cons',series_cons',ih]
    simp only [scaleMode,modeValue,Int.cast_mul]
    ring

/-- Combine two ordered lists of frequencies. Equal frequencies contribute
the sum of their cosine coefficients and the sum of their sine coefficients. -/
def merge : ℕ → List JetMode → List JetMode → List JetMode
  | 0,x,y=>x++y
  | _+1,[],y=>y
  | _+1,x,[]=>x
  | n+1,a::xs,b::ys=>
    if a.1<b.1 then a::merge n xs (b::ys)
    else if b.1<a.1 then b::merge n (a::xs) ys
    else (a.1,a.2.1+b.2.1,a.2.2+b.2.2)::merge n xs ys

theorem merge_value (n : ℕ) (xs ys : List JetMode) (x : ℝ) :
    series (merge n xs ys) x=series xs x+series ys x := by
  induction n generalizing xs ys with
  | zero=>simp [merge,series]
  | succ n ih=>
    cases xs with
    | nil=>simp [merge,series]
    | cons a xs=>
      cases ys with
      | nil=>simp [merge,series]
      | cons b ys=>
        by_cases l : a.1<b.1
        · simp only [merge,if_pos l,series_cons',ih]; ring
        by_cases r : b.1<a.1
        · simp only [merge,if_neg l,if_pos r,series_cons',ih]; ring
        have eq : a.1=b.1 := by omega
        simp only [merge,if_neg l,if_neg r,series_cons',ih,modeValue,Int.cast_add]
        rw [eq]
        ring

def join (xs ys : List JetMode) := merge (xs.length+ys.length) xs ys
theorem join_value (xs ys : List JetMode) (x : ℝ) :
    series (join xs ys) x=series xs x+series ys x := merge_value _ _ _ _

def rawMode (a : Raw) : JetMode :=
  let sign : ℤ := (if a.space=0 then 1 else 2)*(-1)^a.time
  (a.space,sign*a.re,-(sign*a.im))

theorem raw_value (a : Raw) (x : ℝ) :
    modeValue (rawMode a) x=a.derivativeTerm 0 Real.pi x := by
  simp only [modeValue,rawMode,Raw.derivativeTerm,Real.cos_nat_mul_pi,rotatePair,
    realPart,pow_zero,mul_one,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_one]
  split <;> push_cast <;> ring

theorem raw_list_value (l : List Raw) (x : ℝ) :
    series (l.map rawMode) x=(l.map (fun a=>a.derivativeTerm 0 Real.pi x)).sum := by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp only [List.map_cons,series_cons',raw_value,List.sum_cons,ih]

def project (z : ℤ) (l : List Raw) := scaled z (l.map rawMode)
theorem project_value (z : ℤ) (l : List Raw) (x : ℝ) :
    series (project z l) x=(z:ℝ)*(l.map (fun a=>a.derivativeTerm 0 Real.pi x)).sum := by
  rw [project,scaled_value,raw_list_value]

def collect (z : ℤ) : List (List Raw) → List JetMode
  | []=>[]
  | a::xs=>join (project z a) (collect z xs)

theorem collect_value (z : ℤ) (xs : List (List Raw)) (x : ℝ) :
    series (collect z xs) x=(z:ℝ)*(xs.flatten.map (fun a=>a.derivativeTerm 0 Real.pi x)).sum := by
  induction xs with
  | nil=>simp [collect,series]
  | cons a xs ih=>simp only [collect,join_value,project_value,ih,List.flatten_cons,List.map_append,
      List.sum_append,mul_add]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.collect_value
