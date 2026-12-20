import SolitonClassification.Gap.DrivenParity

/-! # The forcing wave and its bounded periodic antiderivative -/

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


def tilt (P Q : Wave) (t : ℝ) := s.sourceX t*read s.A P t+s.sourceY t*read s.A Q t

def antitilt (P Q : Wave) (t : ℝ) :=
  (s.p.a-1)*read s.A (integral (strain P Q)) t+s.p.b*read s.A (integral (shear P Q)) t

theorem split_tilt (P Q : Wave) (t : ℝ) :
    s.tilt P Q t=(s.p.a-1)*read s.A (strain P Q) t+s.p.b*read s.A (shear P Q) t := by
  simp only [tilt,sourceX,sourceY,wx,wy,strain,shear,read,at_add,at_mul,at_sub]
  ring

theorem antitilt_d {P Q : Wave} (a : avg (strain P Q)=0) (b : avg (shear P Q)=0) (t : ℝ) :
    HasDerivAt (s.antitilt P Q) (s.σ t*s.A.phaseSpeed s.ε t*s.tilt P Q t) t := by
  apply (((s.A.from_phase (s.orbit t) (integral_diff a)).const_mul (s.p.a-1)).add
    ((s.A.from_phase (s.orbit t) (integral_diff b)).const_mul s.p.b)).congr_deriv
  rw [s.split_tilt]
  unfold read
  ring

def firstForce (t : ℝ) := coord (s.tilt Selected.A B t) (s.tilt C E t)
def liftForce (t : ℝ) := coord (s.antitilt Selected.A B t) (s.antitilt C E t)
def shiftForce (t : ℝ) := coord (s.A.change realSource (s.sourceX t) (s.sourceY t) t)
    (s.A.change imagSource (s.sourceX t) (s.sourceY t) t)

theorem liftForce_d (t : ℝ) :
    HasDerivAt s.liftForce (((s.σ t*s.A.phaseSpeed s.ε t:ℝ):ℂ)*s.firstForce t) t :=
  coord_d (s.antitilt_d strain_re shear_re t) (s.antitilt_d strain_im shear_im t)

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.liftForce_d
