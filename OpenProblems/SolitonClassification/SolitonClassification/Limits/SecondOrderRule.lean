import SolitonClassification.Limits.FirstOrderRule

/-! # Derivatives of both components of the last weighted correction -/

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

def change (q : Quad) (a b t : ℝ) :=
  a*p.sample q.correction.dx t+b*p.sample q.correction.dy t

include s

theorem prefactor :
    HasDerivAt (fun t => ε^2/p.w t) (m*(ε^2/p.w t*p.sample W t)) t := by
  have u := s.wp
  apply ((hasDerivAt_const _ (ε^2)).div s.dw u.ne').congr_deriv
  rw [zero_mul,zero_sub]
  field_simp

theorem weighted (q : Quad) (z : q.centered) :
    HasDerivAt (fun t => ε^2/p.w t*p.sample q.correction.val t)
      (m*(ε^2/p.w t*(p.sample (residual q) t-p.w t/ε*p.sample q.val t+p.change q a b t))) t := by
  apply ((p.prefactor s).mul (p.quad_rule s q z)).congr_deriv
  simp only [phaseSpeed,sample,residual,change,at_add,at_mul,at_neg]
  ring

theorem last_re :
    HasDerivAt (fun t => ε^2/p.w t*p.sample f₂ t)
      (m*(ε^2/p.w t*(p.sample B₂ t*p.sample g₂ t+p.sample secondRe t-
        p.w t/ε*p.sample realSource.val t+p.change realSource a b t))) t := by
  apply (p.weighted s realSource real_centered).congr_deriv
  simp only [sample,secondRe,at_sub,at_mul,g₂]
  ring

theorem last_im :
    HasDerivAt (fun t => ε^2/p.w t*p.sample g₂ t)
      (m*(ε^2/p.w t*(-p.sample B₂ t*p.sample f₂ t+p.sample secondIm t-
        p.w t/ε*p.sample imagSource.val t+p.change imagSource a b t))) t := by
  apply (p.weighted s imagSource imag_centered).congr_deriv
  simp only [sample,secondIm,at_add,at_mul,f₂]
  ring

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.weighted
#print axioms ClosedSimilarity.Limits.Selected.Arc.last_re
#print axioms ClosedSimilarity.Limits.Selected.Arc.last_im
