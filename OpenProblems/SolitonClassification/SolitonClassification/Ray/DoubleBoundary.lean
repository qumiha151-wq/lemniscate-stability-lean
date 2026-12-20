import SolitonClassification.Ray.CubeBoundary

/-! # Pairs of codimension-two faces cancel -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type} [DecidableEq ι]

def along (N : ℕ) (i : ι) (f : Form ι) : Form ι := fun S => diff N i (f S)

theorem diff_add (N : ℕ) (i : ι) (f g : Field ι) :
    diff N i (f+g)=diff N i f+diff N i g := by
  funext x
  simp only [diff,Pi.add_apply]
  abel

theorem diff_diff (N : ℕ) (i j : ι) (f : Field ι) :
    diff N i (diff N j f)=diff N j (diff N i f) := by
  funext x
  simp only [diff]
  rw [commute x i j]
  abel

theorem bd_add (N : ℕ) (f g : Form ι) (S : List ι) :
    bd N (f+g) S=bd N f S+bd N g S := by
  induction S generalizing f g with
  | nil => simp only [bd];rfl
  | cons j S ih =>
    rw [bd_cons,bd_cons,bd_cons,Pi.add_apply,diff_add,
      show face j (f+g)=face j f+face j g from rfl,ih]
    abel

theorem bd_along (N : ℕ) (i : ι) (f : Form ι) (S : List ι) :
    bd N (along N i f) S=diff N i (bd N f S) := by
  induction S generalizing f with
  | nil => funext x;simp [bd,diff]
  | cons j S ih =>
    rw [bd_cons,bd_cons,diff_add,show face j (along N i f)=along N i (face j f) from rfl,ih]
    exact congrArg (· + _) (diff_diff N j i (f S))

theorem bd_bd (N : ℕ) (f : Form ι) (S : List ι) : bd N (bd N f) S=0 := by
  induction S generalizing f with
  | nil => rw [bd];rfl
  | cons i S ih =>
    have h : face i (bd N f)=along N i f+bd N (face i f) :=
      funext fun T => bd_cons N f i T
    rw [bd_cons,h,bd_add,bd_along,ih,add_zero]
    funext x
    exact CharTwo.add_self_eq_zero (diff N i (bd N f S) x)

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.bd_bd
