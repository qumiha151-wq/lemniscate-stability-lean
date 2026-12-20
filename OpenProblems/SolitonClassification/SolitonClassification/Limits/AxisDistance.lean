import SolitonClassification.Limits.TotalPhase

/-! # An explicit inverse bound for the elliptic variable on the entire stress interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def weightGap (x : ℝ) := (1-x^2)/(4*x^2)

theorem gap_pos {x : ℝ} (i : x∈Ioo (0:ℝ) 1) : 0<weightGap x :=
  div_pos (sub_pos.mpr (pow_lt_one₀ i.1.le i.2 (by decide)))
    (mul_pos (by norm_num) (sq_pos_of_pos i.1))

theorem elliptic_gap {x t : ℝ} (i : x∈Ioo (0:ℝ) 1) (j : t∈Ioc (0:ℝ) 1) :
    ellipseVariable t-ellipseVariable x=(x^2-t^2)*
      (weightGap x+(1-t^2)/(4*x^2*t^2)) := by
  have a := i.1
  have b := j.1
  rw [ellipseVariable,ellipseVariable,weightGap]
  field_simp
  ring

theorem axis_distance {x t : ℝ} (i : x∈Ioo (0:ℝ) 1) (j : t∈Ioc (0:ℝ) 1) :
    weightGap x*|t^2-x^2|≤|ellipseVariable t-ellipseVariable x| := by
  have h : 0≤1-t^2 := sub_nonneg.mpr (pow_le_one₀ j.1.le j.2)
  have d : 0≤(1-t^2)/(4*x^2*t^2) := by positivity
  rw [elliptic_gap i j,abs_mul,abs_sub_comm (x^2),mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (le_add_of_nonneg_right d).trans (le_abs_self _)

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.gap_pos
#print axioms ClosedSimilarity.Limits.Selected.elliptic_gap
#print axioms ClosedSimilarity.Limits.Selected.axis_distance
