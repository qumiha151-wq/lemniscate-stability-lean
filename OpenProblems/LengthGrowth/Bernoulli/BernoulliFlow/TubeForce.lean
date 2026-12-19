import BernoulliFlow.TubeBalance

/-! # Static dissipation estimate with the geometric force -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

namespace Tube
variable (a : Tube)

def A (t : ℝ) := a.g t+a.k t*(a.P t+a.h t^2/2-rms a.h^2/2)
def F (t : ℝ) := a.g t-2/9*K t^3+a.k t^3/2

@[fun_prop] theorem cA : Continuous a.A := by unfold A;fun_prop
@[fun_prop] theorem cF : Continuous a.F := by unfold F;fun_prop

theorem expand (t : ℝ) :
    a.A t*a.F t=a.C t^2+a.U t+(a.g t+K t*a.P t)*baseF t+
      (baseRate/2*a.h t^2-(rms a.h^2/2)*(K t*baseF t)) := by
  unfold A F C U J L N k P baseRate baseF
  ring

theorem dissipation : av (fun t => a.A t*a.F t)=a.Q := by
  rw [av_eq a.expand,av_add (by fun_prop) (by fun_prop),
    av_add (by fun_prop) (by fun_prop),a.cancel,av_add (by fun_prop) (by fun_prop),
    ←rsq,av_sub (by fun_prop) (by fun_prop),av_sm,av_sm,←rsq,base_avg]
  unfold Q;ring

/-- Every phase-critical closed tangent in the tube has a positive
mean-square dissipation bound, with no pointwise curvature hypothesis. -/
theorem estimate :
    0.029*rms a.h^2 ≤ av (fun t => a.A t*a.F t) := by rw [a.dissipation];exact a.coercive
end Tube
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Tube.dissipation
#print axioms BernoulliFlow.Contraction.Tube.estimate
