import SolitonClassification.Limits.SecondOrderRule

/-! # Both lower orders cancel before any limit or averaging is taken -/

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

def errorRe (ε a b t : ℝ) :=
  p.w t*(2*p.x t*a-2*p.y t*b)+ε*(a*atPhase A (p.θ t)+b*atPhase B (p.θ t))+
  ε^2/p.w t*p.change realSource a b t

def errorIm (ε a b t : ℝ) :=
  p.w t*(2*p.y t*a+2*p.x t*b)+ε*(a*atPhase C (p.θ t)+b*atPhase E (p.θ t))+
  ε^2/p.w t*p.change imagSource a b t

def speedRe (ε a b t : ℝ) := ε^2/p.w t*p.sample secondRe t+p.errorRe ε a b t
def speedIm (ε a b t : ℝ) := ε^2/p.w t*p.sample secondIm t+p.errorIm ε a b t

private theorem telescope (m w ε B q r s d e f k l n : ℝ) (wp : 0<w) (ep : 0<ε) :
    m*(w*(B*q+d+k))+ε*(m*(B*r+e-w/ε*d+l))+m*(ε^2/w*(B*s+f-w/ε*e+n))=
    m*(B*(w*q+ε*r+ε^2/w*s)+(ε^2/w*f+(w*k+ε*l+ε^2/w*n))) := by
  field_simp
  ring

include s

theorem re_d :
    HasDerivAt (p.partRe ε) (m*(p.sample B₂ t*p.partIm ε t+p.speedRe ε a b t)) t := by
  apply (((p.base_re s).add ((p.middle_re s).const_mul ε)).add (p.last_re s)).congr_deriv
  exact telescope _ _ _ _ _ _ _ _ _ _ _ _ _ s.wp s.ep

theorem im_d :
    HasDerivAt (p.partIm ε) (m*(-p.sample B₂ t*p.partRe ε t+p.speedIm ε a b t)) t := by
  apply (((p.base_im s).add ((p.middle_im s).const_mul ε)).add (p.last_im s)).congr_deriv
  exact telescope _ _ _ _ _ _ _ _ _ _ _ _ _ s.wp s.ep

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.re_d
#print axioms ClosedSimilarity.Limits.Selected.Arc.im_d
