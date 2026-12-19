import BernoulliFlow.PrimitiveShift
import BernoulliFlow.DensityCheck

/-! # Integrating the differential inequality -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning

namespace Bound.Frame
variable (a : Frame)

def cost (x : ℝ) :=
  (a.g x+shift (a.u x) (a.h x) (a.h x) (a.z x))^2+
    rest (a.u x) (a.h x) (a.h x) (a.z x)

@[fun_prop] theorem cost_c : Continuous a.cost := by
  have p := a.cg
  unfold cost shift rest cur;fun_prop

def low (x : ℝ) :=
  0.03*a.h x^2+0.94556*(a.h x^2-3.8*a.e x^2)+2.68545*a.trial x+a.diff x

@[fun_prop] theorem low_c : Continuous a.low := by unfold low;fun_prop

theorem core (b : ∀ x, |a.h x| ≤ 1.65) :
    0.03*rms a.h^2+0.94556*(rms a.h^2-3.8*rms a.e^2)+2.68545*av a.trial ≤
      av a.cost := by
  have l : av a.low ≤ av a.cost :=
    av_le a.low_c a.cost_c (fun x => local_bound _ _ _ _ _ _ _ (a.law x) (b x))
  unfold low at l
  rw [av_add (by fun_prop) (by fun_prop),a.boundary,add_zero,av_add (by fun_prop) (by fun_prop),
    av_add (by fun_prop) (by fun_prop),av_sm,av_sm,av_sm,
    av_sub (by fun_prop) (by fun_prop),av_sm,←rsq,←rsq] at l
  exact l

theorem estimate (b : ∀ x, |a.h x| ≤ 1.65)
    (ang : 3.8*rms a.e^2 ≤ rms a.h^2)
    (mean : |av a.W| ≤ 0.65*rms a.h) :
    0.03*rms a.h^2 ≤ av a.cost := by
  linarith only [a.core b,a.trial_bound mean,ang]
end Bound.Frame

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Bound.Frame.core
#print axioms BernoulliFlow.Contraction.Bound.Frame.estimate
