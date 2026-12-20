import SolitonClassification.Reflection.ArclengthReturn

/-! # Cumulative curvature and the real lift of the return angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Journey
variable (p : Journey)

open Phased

theorem tangent_integral (s : ℝ) :
    p.tangent s=spin (cumulative p.k s)*p.tangent 0 := by
  let g t := p.tangent t/spin (cumulative p.k t)
  have d (t : ℝ) : HasDerivAt g 0 t := by
    have e := (((cumulative_d p.k_c t).ofReal_comp).mul_const Complex.I).cexp
    apply ((p.tangent_d _).div e (Complex.exp_ne_zero _)).congr_deriv
    rw [show (p.k t:ℂ)*Complex.I*p.tangent t*Complex.exp _-
          p.tangent t*(Complex.exp _*((p.k t:ℂ)*Complex.I))=0 by ring,zero_div]
  have k := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) s 0
  have j : g 0=p.tangent 0 := by simp [g,cumulative,spin_zero]
  rw [j] at k
  rw [mul_comm]
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp k

theorem heading_integral (s : ℝ) : p.headingAt s=cumulative p.k s := by
  have e (t : ℝ) : p.tangent t=spin (p.headingAt t) := p.unit _
  have k (t : ℝ) : spin (p.headingAt t-cumulative p.k t)=1 := by
    apply mul_right_cancel₀ (show spin (cumulative p.k t)≠0 from Complex.exp_ne_zero _)
    rw [spin_sub,one_mul,←e,p.tangent_integral,e 0,p.heading_zero,spin_zero,mul_one]
  have c : Continuous (cumulative p.k) := continuous_iff_continuousAt.mpr
    fun x => (cumulative_d p.k_c x).continuousAt
  have j := no_wrap (f:=fun t => p.headingAt (s*t)-cumulative p.k (s*t))
    ((p.headingAt_c.sub c).comp (continuous_const.mul continuous_id'))
    (by simp [p.heading_zero,cumulative]) (fun t _ => by rw [k];norm_num) (k _)
  simpa only [mul_one,sub_eq_zero] using j

theorem total (n : ℕ) : (∫ t in (0:ℝ)..n*p.length, p.k t)=n*p.turn := by
  change cumulative p.k _=_
  rw [←p.heading_integral,←zero_add ((n:ℝ)*p.length),repeat_angle p.heading_step n,
    p.heading_zero,zero_add]

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.heading_integral
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.total
