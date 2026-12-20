import SolitonClassification.Mirror.TwoLevels

/-! # The two measured stress levels at opposite marks -/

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

theorem opposite_level {a : ℝ} (i : Axis a) (n : ℕ) :
    axisMass n a/ceilingW a=level (axisValue n a) := by
  rw [axisMass,axisValue]
  split
  · rfl
  rw [one_div,i.flip_level]

namespace Run
variable {σ a : ℝ} {n : ℕ} {P : ℕ → Journey} (h : Run σ a n P)
include h

theorem ratio : Tendsto (fun j => lower (P j)/upper (P j)) atTop (𝓝 (target^2)) := by
  rw [←h.axis.floor_ratio]
  exact h.minimum.div h.maximum (ceiling_pos _).ne'

theorem at_mark : Tendsto (fun j => normalizedWidth (P j) 0) atTop (𝓝 (level a)) := by
  have y := tendsto_const_nhds (x:=(1:ℝ)) |>.div h.maximum (ceiling_pos _).ne'
  apply y.congr'
  filter_upwards with j
  rw [Pi.div_apply,normalizedWidth,(P j).w_zero]

theorem at_opposite :
    Tendsto (fun j => normalizedWidth (P j) 1) atTop (𝓝 (level (axisValue n a))) := by
  have y : Tendsto (fun j => (P j).arc.w 1) atTop (𝓝 (axisMass n a)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε i
    filter_upwards [h.width_close i] with j q
    have v := q 1
    rw [mul_one,stripe_integer h.axis.1] at v
    rw [Real.dist_eq];exact v
  rw [←opposite_level h.axis]
  exact y.div h.maximum (ceiling_pos _).ne'

theorem scale : Tendsto (fun j => (√(upper (P j)))⁻¹) atTop (𝓝 (√(ceilingW a))⁻¹) :=
  h.maximum.sqrt.inv₀ (Real.sqrt_pos.mpr (ceiling_pos _)).ne'

end Run

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.ratio
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.at_mark
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.at_opposite
