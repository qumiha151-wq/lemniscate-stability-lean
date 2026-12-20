import SolitonClassification.Gap.PitchWave

/-! # Remove the leading force without dividing by the similarity factor -/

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


def second (t : ℝ) := coord (s.A.sample secondRe t) (s.A.sample secondIm t)
def weight (t : ℝ) := s.ε^2/s.A.w t
def firstEnergy (t : ℝ) := s.p.D*s.A.argument s.ε t-(s.p.D-1)*s.squareTerm t

theorem forcing_eq (t : ℝ) :
    s.A.forcing s.ε (s.sourceX t) (s.sourceY t) t=s.phase t*
      ((s.p.D-1)*s.pulse t+s.ε*s.firstForce t+s.weight t*s.shiftForce t) := by
  rw [←s.pulse_eq,firstForce,shiftForce,←coord_scale,←coord_scale,←coord_add,←coord_add]
  rfl

theorem firstEnergy_d (t : ℝ) :
    HasDerivAt s.firstEnergy ((s.σ t:ℂ)*s.p.D*s.phase t*
      (s.ε*s.firstForce t+s.weight t*(s.second t+s.shiftForce t))) t := by
  have h : s.A.Follows s.ε t (s.σ t) (s.sourceX t) (s.sourceY t) := s.orbit t
  apply (((s.A.identity h).const_mul s.p.D).sub ((s.square_d t).const_mul (s.p.D-1))).congr_deriv
  rw [s.forcing_eq,show s.A.remainder t=s.phase t*s.second t from rfl,weight]
  ring

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.forcing_eq
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.firstEnergy_d
