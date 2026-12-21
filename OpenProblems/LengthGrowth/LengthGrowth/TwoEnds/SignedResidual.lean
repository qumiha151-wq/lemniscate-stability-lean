import LengthGrowth.TwoEnds.SignedIntegral

/-! # The signed L² residual and endpoint velocity estimate of equation (3) -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

open LengthGrowth.Inflections
variable {u v : ℝ → ℝ}

def jointCost (a : Profile) (m l : ℝ) :=
  Real.sqrt (errorSquare a m l) +
    max |anchoredG (joinedCut a m l) l + a.w| |anchoredG (joinedCut a m l) (-m) - a.w|

theorem compare_cost (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    jointCost a m l ≤ armCost a m + armCost a l := by
  obtain ⟨p,n⟩ := signed_speed h hm hl
  rw [jointCost,(signed_square h hm hl).2,p,n,abs_neg,armCost,armCost]
  have b := root_subadd (square_nonneg (zero_le_one.trans hm) (remainder a m))
    (square_nonneg (zero_le_one.trans hl) (remainder a l))
  have e : max |speedError a l| |speedError a m| ≤ |speedError a m| + |speedError a l| :=
    max_le (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
  linarith only [b,e]

/-- No symmetry between the lengths is used. Here R is the reference
scale and the actual endpoints are -m and l. -/
theorem signed_residual (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ m l, R/2 ≤ m → R/2 ≤ l →
      IntervalIntegrable (fun x => (lineError a m l x)^2) volume (-m) l ∧
      jointCost a m l ≤ C * Real.exp (-(1/512)*R) := by
  obtain ⟨B,b,k⟩ := arm_cost h
  refine ⟨B+B,by positivity,fun R hR m l u v => ?_⟩
  have hm : 1 ≤ m := by linarith
  have hl : 1 ≤ l := by linarith
  refine ⟨(signed_square h hm hl).1,(compare_cost h hm hl).trans
    ((add_le_add (k m hm) (k l hl)).trans ?_)⟩
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) b.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) b.le)

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.compare_cost
#print axioms LengthGrowth.TwoEnds.Cut.signed_residual
