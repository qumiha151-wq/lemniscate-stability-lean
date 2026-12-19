import BernoulliFlow.TubePeak

/-! # The reference force cancels exactly against the periodic primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

def baseF (x : ℝ) := 5/18*K x^3
def baseV (x : ℝ) := 5/6*K x*D x
def baseRate := 15/2*rho^4

theorem baseFp : Function.Periodic baseF tau := by intro x;unfold baseF;rw [K_p]
theorem baseVp : Function.Periodic baseV tau := by intro x;unfold baseV;rw [K_p,D_p]

theorem baseFd (x : ℝ) : HasDerivAt baseF (K x*baseV x) x := by
  apply (((K_d x).pow 3).const_mul (5/18)).congr_deriv
  unfold baseV;push_cast;ring

theorem baseVd (x : ℝ) : HasDerivAt baseV (baseRate-K x*baseF x) x := by
  apply (((K_d x).const_mul (5/6)).mul (D_d x)).congr_deriv
  unfold baseRate baseF
  linarith only [first_integral x]

@[fun_prop] theorem baseFc : Continuous baseF := cont baseFd
@[fun_prop] theorem baseVc : Continuous baseV := cont baseVd

theorem base_avg : av (fun x => K x*baseF x)=baseRate := by
  have h := av_int baseVp baseVd (by fun_prop)
  rw [av_sub continuous_const (by fun_prop),av_c] at h
  exact (sub_eq_zero.mp h).symm

namespace Tube
variable (a : Tube)

def P (x : ℝ) := a.h x*K x-a.z x+rms a.h^2/2

@[fun_prop] theorem cP : Continuous a.P := by unfold P;fun_prop

theorem Pp : Function.Periodic a.P tau := by intro x;unfold P;rw [a.jet.pk,K_p,a.zp]
theorem Pd (x : ℝ) : HasDerivAt a.P (K x*a.y x) x := by
  apply ((((a.jet.dk x).mul (K_d x)).sub (a.zd x)).add_const _).congr_deriv
  ring

theorem Pm : av a.P=0 := by
  unfold P;rw [av_add (by fun_prop) continuous_const,av_sub (by fun_prop) a.cz,a.zm,av_c];ring

theorem cancel :
    av (fun t => (a.g t+K t*a.P t)*baseF t)=0 := by
  have i := av_parts a.jet.pv baseFp a.jet.dv baseFd a.cg (by fun_prop)
  have j := av_parts a.Pp baseVp a.Pd baseVd (by fun_prop) (by fun_prop)
  rw [av_eq (fun t => show K t*a.y t*baseV t=a.y t*(K t*baseV t) by ring)] at j
  simp only [mul_sub] at j
  rw [av_sub (by fun_prop) (by fun_prop),av_ms,a.Pm,
    av_eq (fun t => show a.P t*(K t*baseF t)=K t*a.P t*baseF t by ring)] at j
  simp only [add_mul]
  rw [av_add (by fun_prop) (by fun_prop)]
  linarith only [i,j]
end Tube
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.base_avg
#print axioms BernoulliFlow.Contraction.Tube.cancel
