import SolitonClassification.Mirror.MeasureExtrema

/-! # One minimum ratio and two separated marked levels -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def level (a : ℝ) := 1/ceilingW a

theorem ceiling_pos (a : ℝ) : 0<ceilingW a := zero_lt_one.trans_le (le_max_left _ _)

theorem target_sq : target^2<1 := pow_lt_one₀ target_bounds.1.le target_bounds.2 (by decide)

theorem upper_target : ceilingW target=1 := max_eq_left target_sq.le

theorem upper_low : ceilingW target⁻¹=(target^2)⁻¹ := by
  rw [ceilingW,inv_pow]
  exact max_eq_right (one_le_inv₀ (sq_pos_of_pos target_bounds.1) |>.mpr target_sq.le)

theorem level_high : level target=1 := by rw [level,upper_target,div_one]
theorem level_low : level target⁻¹=target^2 := by rw [level,upper_low,one_div,inv_inv]

theorem Axis.floor_ratio {a : ℝ} (b : Axis a) : floorW a/ceilingW a=target^2 := by
  rcases axes.mp b with rfl|rfl
  · rw [floorW,min_eq_right target_sq.le,upper_target,div_one]
  rw [floorW,min_eq_left,←level,level_low]
  rw [inv_pow]
  exact (one_le_inv₀ (sq_pos_of_pos target_bounds.1)).mpr target_sq.le

theorem Axis.flip_level {a : ℝ} (b : Axis a) : a^2/ceilingW a=level a⁻¹ := by
  rcases axes.mp b with rfl|rfl
  · rw [level_low,upper_target,div_one]
  rw [inv_inv,level_high,upper_low,inv_pow,div_self (by have := target_bounds.1;positivity)]

theorem Axis.level_ne {a : ℝ} (b : Axis a) : level a≠level a⁻¹ := by
  rcases axes.mp b with rfl|rfl
  · rw [level_high,level_low];exact target_sq.ne'
  rw [inv_inv,level_low,level_high];exact target_sq.ne

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Axis.floor_ratio
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Axis.flip_level
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Axis.level_ne
