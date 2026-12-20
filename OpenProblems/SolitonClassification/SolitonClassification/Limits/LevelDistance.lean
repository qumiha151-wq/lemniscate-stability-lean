import SolitonClassification.Limits.AxisDistance

/-! # One quadratic identity controls the two preimages and the double root at the minimum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def paired (x y : ℝ) := slope*(ellipseVariable x+ellipseVariable y+1)=offset

def gapFactor (x y : ℝ) := K*slope*weightGap x*weightGap y

theorem gapFactor_pos {x y : ℝ} (i : x∈Ioo (0:ℝ) 1) (j : y∈Ioo (0:ℝ) 1) :
    0<gapFactor x y :=
  mul_pos (mul_pos (mul_pos K_pos slope_pos) (gap_pos i)) (gap_pos j)

theorem angle_factor {x y : ℝ} (h : paired x y) (t : ℝ) :
    angle t-angle x=K*slope*(ellipseVariable t-ellipseVariable x)*
      (ellipseVariable t-ellipseVariable y) := by
  unfold paired at h
  rw [angle,angle,Q,Q]
  linear_combination K*(ellipseVariable t-ellipseVariable x)*h

theorem level_distance {x y t : ℝ} (i : x∈Ioo (0:ℝ) 1) (j : y∈Ioo (0:ℝ) 1)
    (b : t∈Ioc (0:ℝ) 1) (h : paired x y) :
    gapFactor x y*|t^2-x^2| * |t^2-y^2|≤|angle t-angle x| := by
  have f := mul_le_mul (axis_distance i b) (axis_distance j b)
    (mul_nonneg (gap_pos j).le (abs_nonneg _)) (abs_nonneg _)
  rw [angle_factor h,abs_mul,abs_mul,abs_of_pos (mul_pos K_pos slope_pos),gapFactor]
  convert mul_le_mul_of_nonneg_left f (mul_pos K_pos slope_pos).le using 1 <;> first | rfl | ring

theorem nearest_distance {x y t : ℝ} (i : x∈Ioo (0:ℝ) 1) (j : y∈Ioo (0:ℝ) 1)
    (b : t∈Ioc (0:ℝ) 1) (h : paired x y) :
    gapFactor x y*min |t^2-x^2| |t^2-y^2|^2≤|angle t-angle x| := by
  apply le_trans _ (level_distance i j b h)
  rw [mul_assoc,sq (min _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (min_le_left ..) (min_le_right ..) (le_min (abs_nonneg _) (abs_nonneg _))
      (abs_nonneg _)) (gapFactor_pos i j).le

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.angle_factor
#print axioms ClosedSimilarity.Limits.Selected.level_distance
#print axioms ClosedSimilarity.Limits.Selected.nearest_distance
