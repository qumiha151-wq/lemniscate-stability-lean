import SolitonClassification.Reflection.CompactInterval

/-! # A monotone coordinate for the slope of the actual rotation graph -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Fold
open Series

def slopeAt (j : ℕ) (t : ℝ) := (K*variableRate t)⁻¹*deriv (Series.scaled j) t

theorem negative {a : ℝ} (i : a∈Ioo (0:ℝ) 1) : K*variableRate a<0 :=
  mul_neg_of_pos_of_neg K_pos (rate_negative i)

theorem coefficient_cd {t : ℝ} (i : t∈Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun x => (K*variableRate x)⁻¹) t := by
  have b := i.1
  apply ContDiffAt.inv
  · apply contDiffAt_const.mul
    exact ((contDiffAt_id.pow 4).sub contDiffAt_const).div
      (contDiffAt_const.mul (contDiffAt_id.pow 3)) (by change 2*t^3≠0;positivity)
  exact (negative i).ne

theorem slope_series {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    Compatible slopeAt tilt a := by
  obtain ⟨F,b,c⟩ := (series i).2.2.diff
  refine ⟨fun t => (K*variableRate t)⁻¹ • F t,?_,?_⟩
  · filter_upwards [b,isOpen_Ioo.mem_nhds i] with t h w
    refine ⟨(coefficient_cd w).smul h.1,?_⟩
    rw [ContinuousMap.smul_apply,smul_eq_mul,←h.2,(angle_d w.1).deriv,inv_mul_cancel_left₀
      (negative w).ne]
  filter_upwards [c] with u v
  rw [slopeAt,v,ContinuousMap.smul_apply,smul_eq_mul]

theorem slope_formula {t : ℝ} (i : t∈Ioo (0:ℝ) 1) (j : ℕ) :
    deriv (Series.scaled j) t=K*variableRate t*slopeAt j t := by
  rw [slopeAt,mul_inv_cancel_left₀ (negative i).ne]

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.slope_series
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.slope_formula
