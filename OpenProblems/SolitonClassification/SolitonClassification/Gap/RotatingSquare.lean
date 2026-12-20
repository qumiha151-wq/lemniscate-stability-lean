import SolitonClassification.Gap.RotatingPoint

/-! # Exact transport of the uncorrected rotating square -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)


def pulse (t : ℝ) : ℂ := 2*s.A.w t*s.point t*s.beam t
def squareTerm (t : ℝ) : ℂ := s.phase t*s.A.w t*s.point t^2

theorem square_d (t : ℝ) :
    HasDerivAt s.squareTerm ((s.σ t:ℂ)*s.phase t*(s.p.D*s.pulse t)) t := by
  apply (((s.phase_d t).mul (s.orbit t).dw.ofReal_comp).mul ((s.point_d t).pow 2)).congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,baseRate,pulse,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

def direct (t : ℝ) := 2*s.A.x t*s.sourceX t-2*s.A.y t*s.sourceY t
def cross (t : ℝ) := 2*s.A.y t*s.sourceX t+2*s.A.x t*s.sourceY t

theorem pulse_eq (t : ℝ) :
    coord (s.A.w t*s.direct t) (s.A.w t*s.cross t)=(s.p.D-1)*s.pulse t := by
  have h : coord (s.direct t) (s.cross t) = 2*s.point t*coord (s.sourceX t) (s.sourceY t) := by
    unfold direct cross point
    apply Complex.ext <;> simp [coord]
    ring
  rw [coord_scale,h,s.rotate_source,pulse]
  ring

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.square_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.pulse_eq
