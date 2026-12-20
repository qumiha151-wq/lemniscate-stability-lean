import SolitonClassification.Ray.DiameterConvergence
import SolitonClassification.Limits.PeakFrequency
import SolitonClassification.Limits.ArcEstimates

/-! # Removing the moving origin and the stress normalization from the frequency integral -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

def rate (s : ℝ) := √(2*‖p.z.x.S s‖)

theorem rate_c : Continuous p.rate := by
  have j := continuous_iff_continuousAt.mpr (fun t => (p.z.x.dS t).continuousAt)
  exact (j.norm.const_mul _).sqrt

theorem rate_period : Function.Periodic p.rate p.length := by
  intro s
  rw [rate,rate,(p.closes s).2.2]

theorem rate_mirror (s : ℝ) : p.rate (p.length-s) = p.rate s := by
  simp [rate,(p.mirror s).2.2]

theorem slow_rate (t : ℝ) :
    p.profile.slow.r t = p.rate (p.profile.A*t+p.profile.o)/p.profile.A := by
  rw [Motion.r,p.profile.slow_size]
  change √(2*(Radius.stress p.curve _/_)) = _
  rw [p.curve_stress,← mul_div_assoc,Real.sqrt_div (by positivity),
    Real.sqrt_sq p.profile.Ap.le,Profile.arcAt,add_comm p.profile.o]
  rfl

theorem frequency_integral :
    p.profile.arcFrequency 0 p.profile.length * p.profile.H * cycle =
      ∫ s in (0:ℝ)..p.length, p.rate s := by
  have a := p.profile.Ap
  have c := cycle_pos
  have e : p.profile.A*p.profile.length+p.profile.o = p.profile.o + p.length := by
    rw [Profile.length,mul_div_cancel₀ _ a.ne',add_comm]
    rfl
  rw [Profile.arcFrequency]
  simp_rw [p.slow_rate]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_add p.rate a.ne',
    mul_zero,zero_add,e,p.rate_period.intervalIntegral_add_eq _ 0,zero_add,
    smul_eq_mul,← p.profile.A_sq]
  field_simp

theorem double_rate :
    p.profile.arcFrequency 0 p.profile.length * p.profile.H * cycle =
      2*(∫ s in (0:ℝ)..p.half, p.rate s) := by
  have e := intervalIntegral.integral_comp_sub_left p.rate (a:=0) (b:=p.half) p.length
  simp_rw [p.rate_mirror,sub_zero,show p.length-p.half = p.half by unfold length;ring] at e
  rw [p.frequency_integral,← intervalIntegral.integral_add_adjacent_intervals
    (p.rate_c.intervalIntegrable 0 p.half) (p.rate_c.intervalIntegrable _ p.length),← e,two_mul]

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.double_rate
