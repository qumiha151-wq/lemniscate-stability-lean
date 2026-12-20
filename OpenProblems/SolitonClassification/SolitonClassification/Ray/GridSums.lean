import SolitonClassification.Ray.DoubleBoundary

/-! # One-dimensional telescoping and sums over lists of directions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type} [DecidableEq ι]

def line (N : ℕ) (i : ι) (f : Field ι) (x : Grid ι) :=
  ∑ m ∈ Finset.range N, f (move x i m)

def box (N : ℕ) : List ι → Field ι → Field ι
  | [] => id
  | i::S => fun f => line N i (box N S f)

theorem telescope (N : ℕ) (i : ι) (f : Field ι) :
    line N i (diff 1 i f)=diff N i f := by
  funext x
  induction N with
  | zero =>
    rw [line,Finset.range_zero,Finset.sum_empty,diff,stay,CharTwo.add_self_eq_zero]
  | succ N ih =>
    rw [line,Finset.sum_range_succ,←line,ih,diff,diff,diff,twice]
    have h := CharTwo.add_self_eq_zero (f (move x i N))
    calc
      _ = f (move x i (N+1))+f x+(f (move x i N)+f (move x i N)) := by abel
      _ = _ := by rw [h,add_zero]

theorem line_add (N : ℕ) (i : ι) (f g : Field ι) :
    line N i (f+g)=line N i f+line N i g := by
  funext x
  simp only [line,Pi.add_apply,Finset.sum_add_distrib]

theorem line_diff (N M : ℕ) (i j : ι) (f : Field ι) :
    line N i (diff M j f)=diff M j (line N i f) := by
  funext x
  simp only [line,diff,Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun m _ => congrArg f (commute x i j _ _))

theorem box_add (N : ℕ) (S : List ι) (f g : Field ι) :
    box N S (f+g)=box N S f+box N S g := by
  induction S with
  | nil => rfl
  | cons i S ih => simp only [box,ih,line_add]

theorem box_diff (N M : ℕ) (S : List ι) (j : ι) (f : Field ι) :
    box N S (diff M j f)=diff M j (box N S f) := by
  induction S with
  | nil => rfl
  | cons i S ih => simp only [box,ih,line_diff]

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.telescope
#print axioms ClosedSimilarity.Limits.Ray.Cube.box_diff
