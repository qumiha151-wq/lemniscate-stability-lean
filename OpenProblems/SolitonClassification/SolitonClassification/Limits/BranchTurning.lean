import SolitonClassification.Limits.IntegratedHeading

/-! # The real turning angle over repeated periods, including its sign -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

theorem heading_integral (s : ℝ) : r.headingAt s=cumulative r.k s := by
  have e (t : ℝ) : r.tangent t=spin (r.headingAt t) := r.direction_eq _
  have k (t : ℝ) : spin (r.headingAt t-cumulative r.k t)=1 := by
    apply mul_right_cancel₀ (show spin (cumulative r.k t)≠0 from Complex.exp_ne_zero _)
    rw [spin_sub,one_mul,←e,r.tangent_integral,e 0,r.heading_zero,spin_zero,mul_one]
  have c : Continuous (cumulative r.k) := continuous_iff_continuousAt.mpr
    fun x => (cumulative_d r.k_c x).continuousAt
  have j := no_wrap (f:=fun t => r.headingAt (s*t)-cumulative r.k (s*t))
    ((r.heading_cont.sub c).comp (continuous_const.mul continuous_id'))
    (by simp [r.heading_zero,cumulative]) (fun t _ => by rw [k];norm_num) (k _)
  simpa only [mul_one,sub_eq_zero] using j

theorem total (n : ℕ) : (∫ t in (0:ℝ)..n*r.length, r.k t)=n*r.turn := by
  change cumulative r.k _=_
  rw [←r.heading_integral,←zero_add ((n:ℝ)*r.length),repeat_angle r.heading_step n,
    r.heading_zero,zero_add]

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.heading_integral
#print axioms ClosedSimilarity.Limits.Branch.ArcData.total
