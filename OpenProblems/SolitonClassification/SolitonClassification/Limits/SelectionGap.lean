import SolitonClassification.Limits.OptimalGap

/-! # The vanishing-drift value determines the stress ratio with a linear modulus -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def targetFactor := K*slope*weightGap target

theorem targetFactor_pos : 0<targetFactor :=
  mul_pos (mul_pos K_pos slope_pos) (gap_pos target_bounds)

theorem target_distance {t : ℝ} (i : t∈Ioc (0:ℝ) 1) :
    targetFactor*|t^2-target^2|≤|angle t| := by
  have v := axis_distance target_bounds i
  have w : 0≤ellipseVariable t := by unfold ellipseVariable;positivity
  have f : Q (ellipseVariable t)=slope*(ellipseVariable t-ellipseVariable target) := by
    have a := target_eq
    unfold Q at a ⊢
    linarith only [a]
  rw [angle,f,abs_mul,abs_mul slope,abs_of_pos slope_pos,abs_of_pos
    (mul_pos K_pos (by positivity)),targetFactor,mul_assoc (K*slope)]
  apply le_trans (mul_le_mul_of_nonneg_left v (mul_pos K_pos slope_pos).le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right K_pos.le
    (le_add_of_nonneg_right w)) (mul_nonneg slope_pos.le (abs_nonneg _))

theorem measured_target {δ ε B : ℝ} {p : Profile} {u : ℝ}
    (d : 0<δ) (b : Returns δ B p u) (h : Estimate p u ε) :
    targetFactor*|p.minimumStress-target^2| < |measuredAngle p u|+ε := by
  obtain ⟨i,j⟩ := ratio_range b d
  have k := target_distance i
  rw [j] at k
  apply lt_of_le_of_lt k
  have t := h.inflection
  rw [countError,abs_sub_comm] at t
  have v := (abs_sub_abs_le_abs_sub _ _).trans_lt t
  linarith only [v]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.target_distance
#print axioms ClosedSimilarity.Limits.Selected.measured_target
