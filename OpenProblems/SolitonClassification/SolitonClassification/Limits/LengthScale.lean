import SolitonClassification.Limits.PassingPeriods

/-! # Exact length constants and the strict gap between the two speeds -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open BernoulliGeometry

theorem gamma_lt_one : γ<1 := by
  have b : (2*π)*(2/3) ≤ cycle := by
    have i (x : ℝ) : 2/3 ≤ speed x := by
      have k : root x ≤ 3/2 := by
        nlinarith [root_sq x,sin_sq_add_cos_sq x,sq_nonneg (sin x)]
      rw [speed,←one_div,le_div_iff₀ (root_pos _)]
      linarith
    have m := intervalIntegral.integral_mono_on (μ:=volume)
      (show 0≤2*π by positivity) (intervalIntegrable_const (c:=(2:ℝ)/3))
      (speed_continuous.intervalIntegrable _ _) (fun x _ => i x)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at m
    exact m
  rw [γ,div_lt_iff₀ (sq_pos_of_pos cycle_pos)]
  nlinarith [pi_gt_three]

def D := 3*omega0
def halfTime := 1/omega0
def minLength := 2*(halfTime+D)

theorem D_pos : 0<D := mul_pos (by norm_num) omega0_pos
theorem half_pos : 0<halfTime := one_div_pos.mpr omega0_pos
theorem cross_duration : γ*halfTime=D := by
  rw [←freq,halfTime,D]
  field_simp [omega0_pos]

theorem D_sq : D^2=3*γ := by rw [←freq,D];ring

theorem minLength_eq : minLength=2*D*(1+1/γ) := by
  have h : D/γ=halfTime := by rw [←cross_duration,mul_div_cancel_left₀ _ γ_pos.ne']
  rw [minLength,show 2*D*(1+1/γ)=2*(D/γ+D) by ring,h]

theorem length_gap : minLength<4*halfTime := by
  unfold minLength
  nlinarith [cross_duration,mul_lt_mul_of_pos_right gamma_lt_one half_pos]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.gamma_lt_one
#print axioms ClosedSimilarity.Limits.minLength_eq
#print axioms ClosedSimilarity.Limits.length_gap
