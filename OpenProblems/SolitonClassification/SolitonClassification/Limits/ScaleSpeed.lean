import SolitonClassification.Limits.ScaleOrbit

/-! # Compatibility of the physical and section time changes -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Scaled
variable {r s e y : ℝ} {z : Box} (a : Scaled r s e y z)
include a

theorem up (t : ℝ) : 0<u z t := lt_of_lt_of_le (by norm_num) (a.first t)
theorem hp (t : ℝ) : 0<h z t := lt_of_lt_of_le (by norm_num) (a.second t)
theorem dp (t : ℝ) : 0<lapse z t := mul_pos (a.up t) (a.hp t)

theorem scaled_speed (t : ℝ) :
    speed (eps r) (M (t+crest)) (V (t+crest)) (rescale s z t)=s/lapse z t := by
  have i := a.up t
  have j := a.hp t
  have k := a.ratio
  have v := a.fast
  rw [speed,rescale_load,show W (rescale s z t)=(s/u z t)^2 from rfl,
    Real.sqrt_sq (div_pos k i).le,lapse_eq,eps]
  field_simp
  linear_combination 2*r*s^2*a.h_eq t + M (t+crest)*force z t*u z t^3*h z t*a.link

theorem scaled_zero : W (comparePath r s z 0)=s^2 := by
  simp only [comparePath,rescale,W,mul_zero,a.data.2.2,div_one]

end Scaled

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Scaled.scaled_speed
#print axioms ClosedSimilarity.Limits.Branch.Scaled.scaled_zero
