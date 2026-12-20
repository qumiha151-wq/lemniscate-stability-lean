import SolitonClassification.Limits.ZeroOrderRule

/-! # The first correction creates precisely the centered quadratic source -/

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

theorem middle_re :
    HasDerivAt (p.sample f₁)
      (m*(p.sample B₂ t*p.sample g₁ t+p.sample realSource.val t-
        p.w t/ε*p.sample leadingRe t+(a*atPhase A (p.θ t)+b*atPhase B (p.θ t)))) t := by
  apply (p.first_re s).congr_deriv
  simp only [phaseSpeed,sample,←source_real,sourceRe,at_add,at_sub,at_mul]
  ring

theorem middle_im :
    HasDerivAt (p.sample g₁)
      (m*(-p.sample B₂ t*p.sample f₁ t+p.sample imagSource.val t-
        p.w t/ε*p.sample leadingIm t+(a*atPhase C (p.θ t)+b*atPhase E (p.θ t)))) t := by
  apply (p.first_im s).congr_deriv
  simp only [phaseSpeed,sample,←source_imag,sourceIm,at_add,at_sub,at_mul]
  ring

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.middle_re
#print axioms ClosedSimilarity.Limits.Selected.Arc.middle_im
