import BernoulliFlow.WeightedPeriod

/-! # The cancellation in the periodic primitive -/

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

def W (x : ℝ) := a.z x-3/4*vel (a.w x)*a.e x
def R (x : ℝ) := vel (a.w x)*a.h x/4+cur (a.u x)^3*a.e x/6
def trial (x : ℝ) := primitiveTest (a.u x) (a.w x) (a.h x) (a.z x) (a.e x)

@[fun_prop] theorem W_c : Continuous a.W := by unfold W vel;fun_prop
@[fun_prop] theorem R_c : Continuous a.R := by unfold R cur vel;fun_prop
@[fun_prop] theorem trial_c : Continuous a.trial := by unfold trial primitiveTest cur vel;fun_prop

theorem W_p : Function.Periodic a.W tau := by intro x;rw [W,W,a.zp,a.wp,a.ep]

theorem W_d (x : ℝ) : HasDerivAt a.W (a.σ*a.R x) x := by
  apply ((a.dz x).sub ((((a.dw x).const_mul (3*r^2)).const_mul (3/4)).mul (a.de x))).congr_deriv
  unfold R vel cur;ring

theorem variance_bound : rms a.W^2 ≤ rms a.R^2+(av a.W)^2 := by
  have l := variance a.W_p a.W_d (a.R_c.const_mul _)
  rw [rms_scale] at l
  linarith only [l,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ a.sp.le a.sl 2) (sq_nonneg (rms a.R))]

theorem trial_bound (m : |av a.W| ≤ 0.65*rms a.h) : 0 ≤ av a.trial := by
  have e : a.trial=(fun x => a.R x^2-a.W x^2+0.65^2*a.h x^2) := rfl
  rw [e,av_add (by fun_prop) (by fun_prop),av_sub (by fun_prop) (by fun_prop),av_sm,
    ←rsq,←rsq,←rsq]
  have n := pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [sq_abs] at n
  linarith only [a.variance_bound,n]

end Bound.Frame

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Bound.Frame.W_d
#print axioms BernoulliFlow.Contraction.Bound.Frame.variance_bound
#print axioms BernoulliFlow.Contraction.Bound.Frame.trial_bound
