import SolitonClassification.Gap.CancelLeading

/-! # Transport the first-order correction with its exact stress weight -/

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


def spinRate (t : ℝ) : ℂ := (s.A.sample B₂ t:ℂ)*Complex.I
def fastRate (t : ℝ) : ℂ := s.A.sample fast t
def decayRate (t : ℝ) : ℂ := s.A.sample Selected.W t

theorem weight_d (t : ℝ) :
    HasDerivAt (fun t => (s.weight t:ℂ)) ((s.σ t:ℂ)*s.weight t*s.decayRate t) t := by
  apply (s.A.prefactor (s.orbit t)).ofReal_comp.congr_deriv
  simp only [Complex.ofReal_mul,weight,decayRate,mul_assoc]

theorem transport_phase (t : ℝ) :
    (s.weight t:ℂ)*s.A.phaseSpeed s.ε t=s.ε+s.weight t*s.fastRate t := by
  have h := s.ep
  simp only [weight,Arc.phaseSpeed,fastRate,Complex.ofReal_add,mul_add]
  congr 1
  norm_cast
  have i := s.wp t
  field_simp

def consumed (t : ℝ) := (s.decayRate t+s.spinRate t)*s.liftForce t+s.fastRate t*s.firstForce t
def remedy (t : ℝ) := s.p.D*s.phase t*s.weight t*s.liftForce t

theorem remedy_d (t : ℝ) :
    HasDerivAt s.remedy ((s.σ t:ℂ)*s.p.D*s.phase t*
      (s.ε*s.firstForce t+s.weight t*s.consumed t)) t := by
  apply ((((s.phase_d t).const_mul s.p.D).mul (s.weight_d t)).mul (s.liftForce_d t)).congr_deriv
  simp only [Pi.mul_apply,Complex.ofReal_mul,consumed,spinRate]
  linear_combination (s.σ t:ℂ)*s.p.D*s.phase t*s.firstForce t*s.transport_phase t

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.transport_phase
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.remedy_d
