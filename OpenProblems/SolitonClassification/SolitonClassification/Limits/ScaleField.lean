import SolitonClassification.Limits.ScaleSpeed

/-! # The exact scaled field in the moving phase -/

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

theorem scaled_field (t : ℝ) :
    Phased.field (eps r) (M (t+crest)) (V (t+crest)) (rescale s z t)=
      triple ((M (t+crest)^2*lapse z t+eta z t*twist z t)/s)
        ((-V (t+crest)*lapse z t-chi z t*twist z t)/s)
        (V (t+crest)*force z t*lapse z t) := by
  rw [Phased.field,a.scaled_speed,raw,rescale_load,twist_eq]
  have i := a.ratio
  have j := a.up t
  simp only [inv_div,triple,rescale,A,B,X,Y,W,Prod.smul_mk,smul_eq_mul,mul_zero,zero_mul,
    one_mul,add_zero,zero_sub]
  ext <;> field_simp

end Scaled

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Scaled.scaled_field
