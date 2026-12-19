import SolitonClassification.Limits.SupportFloor

/-! # A support with very few zeros must stay near peak stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem stress_loss (i : 1≤p.H) {s : ℝ} (j : 0≤s) :
    1-universal*s≤p.slow.w s := by
  have k := (p.windowData i).lip s 0
  rw [p.slow_peak,sub_zero,abs_of_nonneg j] at k
  linarith [(abs_le.mp k).1]

theorem minimum_loss (i : 1≤p.H) {u : ℝ} (h : p.SupportLap u) :
    1-universal*u≤p.minimumStress := by
  obtain ⟨x,_,k,_⟩ := p.least_stress
  obtain ⟨s,j,m⟩ := (p.w_period h).exists_mem_Ico h.positive x 0
  rw [zero_add] at j
  rw [←k,m]
  exact le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left j.2.le
    (zero_le_one.trans universal_large))) (p.stress_loss i j.1)

theorem initial_rate (i : 1≤p.H) {s : ℝ} (j : 0≤s) (h : universal*s≤1/2) :
    (1/cycle)*s≤p.arcFrequency 0 s := by
  have m := intervalIntegral.integral_mono_on (μ:=volume) j
    (intervalIntegrable_const (c:=(1:ℝ))) (p.slow.r_c.intervalIntegrable _ _)
    (fun x a => by
      have w := p.stress_loss i a.1
      have l := mul_le_mul_of_nonneg_left a.2 (zero_le_one.trans universal_large)
      rw [Motion.r,Real.one_le_sqrt]
      linarith)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at m
  rw [arcFrequency,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right m cycle_pos.le

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.minimum_loss
#print axioms ClosedSimilarity.Limits.Profile.initial_rate
