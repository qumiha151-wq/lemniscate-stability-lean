import BernoulliFlow.OscillatorScale

/-! # The shifted square and the lower order terms in physical units -/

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

def k (x : ℝ) := K x+a.h x
def L (x : ℝ) := 5/4*K x^2+3/2*K x*a.h x+a.h x^2/2
def C (x : ℝ) := a.g x+a.L x*a.h x-a.k x*a.z x/2
def J (x : ℝ) := 17/48*K x^4+5/36*K x^3*a.h x-15/4*rho^4
def N (x : ℝ) := 5/18*K x^3+K x^2*a.k x/4
def U (x : ℝ) := a.J x*a.h x^2-a.N x*a.h x*a.z x-a.k x^2/4*a.z x^2
def Q := rms a.C^2+av a.U

@[fun_prop] theorem ck : Continuous a.k := by unfold k;fun_prop
@[fun_prop] theorem cL : Continuous a.L := by unfold L;fun_prop
@[fun_prop] theorem cC : Continuous a.C := by unfold C;fun_prop
@[fun_prop] theorem cJ : Continuous a.J := by unfold J;fun_prop
@[fun_prop] theorem cN : Continuous a.N := by unfold N;fun_prop
@[fun_prop] theorem cU : Continuous a.U := by unfold U;fun_prop

theorem frame_avg : |av a.frame.W| ≤ 0.65*rms a.frame.h := by
  have w (x : ℝ) : a.frame.W x=(1/ratio^2)*a.W x := by
    simp only [Bound.Frame.W,frame,vel_vel,W]
    ring
  rw [av_eq w,av_sm,abs_mul,abs_of_pos (by have := scale_pos;positivity : 0<1/ratio^2),
    a.frame_rms]
  have i := a.avg_W
  have p := scale_pos
  field_simp
  linarith only [i]

theorem frame_angle : 3.8*rms a.frame.e^2 ≤ rms a.frame.h^2 := by
  rw [a.frame_rms]
  change 3.8*rms a.e^2 ≤ _
  have j : rms a.h ≤ rms a.h/ratio :=
    (le_div_iff₀ scale_pos).mpr (mul_le_of_le_one_right (rn _) scaled.2)
  linarith only [pow_le_pow_left₀ (rn _) (a.dev.improved a.cap) 2,
    pow_le_pow_left₀ (rn _) j 2,sq_nonneg (rms a.h)]

theorem frame_cost (t : ℝ) :
    ratio^6*a.frame.cost t=a.C t^2+a.U t := by
  simp only [Bound.Frame.cost,Bound.shift,Bound.rest,frame,cur_osc]
  have r : rho=ratio*Bound.r := by unfold ratio Bound.r;norm_num
  unfold C U J L N k
  rw [r]
  field_simp [scale_pos.ne']
  ring

theorem frame_Q : ratio^6*av a.frame.cost=a.Q := by
  rw [←av_sm,av_eq a.frame_cost,av_add (by fun_prop) (by fun_prop),←rsq]
  rfl

theorem subcritical (b : ∀ t, |a.h t| ≤ 1.64) : 0.029*rms a.h^2 ≤ a.Q := by
  have i := a.frame.estimate (by
    intro t
    change |a.h t/ratio| ≤ _
    rw [abs_div,abs_of_pos scale_pos,div_le_iff₀ scale_pos]
    linarith only [b t,scaled.1]) a.frame_angle a.frame_avg
  rw [a.frame_rms] at i
  rw [←a.frame_Q]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left i (pow_nonneg scale_pos.le 6))
  rw [show ratio^6*(0.03*(rms a.h/ratio)^2)=0.03*ratio^4*rms a.h^2 by
    field_simp [scale_pos.ne']]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [pow_le_pow_left₀ (by norm_num) scaled.1 4]) (sq_nonneg _)

end Tube
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Tube.frame_Q
#print axioms BernoulliFlow.Contraction.Tube.subcritical
