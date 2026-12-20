import SolitonClassification.Limits.LinearRule

/-! # Separate rotation of the moving frame from the zeroth-order source -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Arc
variable (p : Arc) {ε t m a b : ℝ} (s : p.Follows ε t m a b)

include s

theorem base_re :
    HasDerivAt (fun t => p.w t*f₀ (p.x t) (p.y t))
      (m*(p.w t*(p.sample B₂ t*g₀ (p.x t) (p.y t)+p.sample leadingRe t+
        (2*p.x t*a-2*p.y t*b)))) t := by
  apply (s.dw.mul (((s.dx.pow 2).const_add (3*γ)).sub (s.dy.pow 2))).congr_deriv
  simp only [sample,←leading_real,at_scale,at_sub,Pi.sub_apply,
    Pi.pow_apply,f₀,g₀]
  ring

theorem base_im :
    HasDerivAt (fun t => p.w t*g₀ (p.x t) (p.y t))
      (m*(p.w t*(-p.sample B₂ t*f₀ (p.x t) (p.y t)+p.sample leadingIm t+
        (2*p.y t*a+2*p.x t*b)))) t := by
  apply (s.dw.mul ((s.dx.const_mul 2).mul s.dy)).congr_deriv
  simp only [sample,←leading_imag,at_add,at_scale,at_sub,Pi.mul_apply,
    f₀,g₀]
  ring

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.base_re
#print axioms ClosedSimilarity.Limits.Selected.Arc.base_im
