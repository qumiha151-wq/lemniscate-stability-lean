import SolitonClassification.Sheets.CellSolutions

/-! # A single secant determinant tests uniqueness and transversality -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace LocalArc

structure Track where
  X : ℝ → ℝ
  Y : ℝ → ℝ

def Hit (f g : Track) (a b : ℝ) := f.X a+g.X b=0 ∧ f.Y a=g.Y b

def rate (F : ℝ → ℝ) (a b : ℝ) :=
  if a=b then deriv F a else (F b-F a)/(b-a)

@[simp] theorem rate_self (F : ℝ → ℝ) (a : ℝ) : rate F a a=deriv F a := by simp [rate]

theorem rate_mul (F : ℝ → ℝ) (a b : ℝ) : rate F a b*(b-a)=F b-F a := by
  by_cases i : a=b
  · simp [i]
  rw [rate,if_neg i,div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm i))]

theorem rate_symm (F : ℝ → ℝ) (a b : ℝ) : rate F a b=rate F b a := by
  by_cases i : a=b
  · rw [i]
  rw [rate,rate,if_neg i,if_neg (Ne.symm i),←neg_sub (F b),←neg_sub b,neg_div_neg_eq]

def determinant (f g : Track) (a b u v : ℝ) :=
  rate f.X a u*rate g.Y b v+rate g.X b v*rate f.Y a u

theorem Hit.same {f g : Track} {a b u v : ℝ} (h : Hit f g a b)
    (k : Hit f g u v) (p : determinant f g a b u v≠0) : u=a ∧ v=b := by
  have X : rate f.X a u*(u-a)+rate g.X b v*(v-b)=0 := by
    rw [rate_mul,rate_mul];linarith [h.1,k.1]
  have Y : rate f.Y a u*(u-a)-rate g.Y b v*(v-b)=0 := by
    rw [rate_mul,rate_mul,h.2,k.2,sub_self]
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero_iff_left p).mp
    unfold determinant
    linear_combination rate g.Y b v*X + rate g.X b v*Y
  · apply sub_eq_zero.mp
    apply (mul_eq_zero_iff_left p).mp
    unfold determinant
    linear_combination rate f.Y a u*X - rate f.X a u*Y

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Hit.same
