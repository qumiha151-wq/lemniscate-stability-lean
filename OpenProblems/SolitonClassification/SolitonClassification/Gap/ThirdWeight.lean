import SolitonClassification.Gap.ThirdHarmonic

/-! # Transport of the singular weight and the weighted cubic term -/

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


def gain (t : ℝ) := s.ε/s.A.w t
def shiftRate (t : ℝ) := s.slowPart t+s.fastRate t*(s.mean t-s.second t)
def fourth (t : ℝ) := (2*s.decayRate t+s.spinRate t)*s.third t+s.shiftRate t
def cubicTerm (t : ℝ) := s.p.D*s.phase t*s.weight t*s.gain t*s.third t

theorem gain_pos (t : ℝ) : 0<s.gain t := div_pos s.ep (s.wp _)

theorem gain_d (t : ℝ) :
    HasDerivAt (fun x => (s.gain x:ℂ)) ((s.σ t:ℂ)*s.gain t*s.decayRate t) t := by
  have h := s.wp t
  apply ((hasDerivAt_const _ s.ε).div (s.orbit t).dw h.ne').ofReal_comp.congr_deriv
  rw [gain,decayRate]
  norm_cast
  field_simp
  ring

theorem phase_gain (t : ℝ) :
    (s.gain t:ℂ)*s.A.phaseSpeed s.ε t=1+s.gain t*s.fastRate t := by
  simp only [gain,Arc.phaseSpeed,fastRate,Complex.ofReal_add,mul_add]
  congr 1
  norm_cast
  have h := s.ep
  have i := s.wp t
  field_simp

theorem weighted_third (t : ℝ) :
    HasDerivAt (fun x => (s.gain x:ℂ)*s.third x) ((s.σ t:ℂ)*
      (s.mean t-s.second t+s.gain t*(s.decayRate t*s.third t+s.shiftRate t))) t := by
  apply ((s.gain_d t).mul (s.third_d t)).congr_deriv
  rw [shiftRate]
  linear_combination (s.σ t:ℂ)*(s.mean t-s.second t)*s.phase_gain t

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.gain_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.weighted_third
