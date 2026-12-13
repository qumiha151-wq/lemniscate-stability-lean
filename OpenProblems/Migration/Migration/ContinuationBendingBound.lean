import Migration.ContinuationForcingJet

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes

theorem first_jet_fourth_integral {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) :
    (∫ x in (0:ℝ)..period, (iteratedDeriv 1 f x)^4) ≤
      2 * jetEn 1 f * Real.sqrt (jetEn 1 f * jetEn 2 f) := by
  let m := 2 * Real.sqrt (jetEn 1 f * jetEn 2 f)
  have m0 : 0 ≤ m := by unfold m; positivity
  have m2 : m^2 = 4 * jetEn 1 f * jetEn 2 f := by
    unfold m
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (jetEn_nonneg 1 f) (jetEn_nonneg 2 f))]
    ring
  have pt (x : ℝ) (hx : x ∈ Icc 0 period) :
      (iteratedDeriv 1 f x)^4 ≤ m * (iteratedDeriv 1 f x)^2 := by
    have b : (iteratedDeriv 1 f x)^2 ≤ m := by
      apply le_of_sq_le_sq _ m0
      rw [← pow_mul, m2]
      exact first_jet_fourth sm per x hx
    nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (iteratedDeriv 1 f x))]
  have c : Continuous (fun x => (iteratedDeriv 1 f x)^4) := (smooth_jet sm 1).pow 4
  have d : Continuous (fun x => m * (iteratedDeriv 1 f x)^2) :=
    ((smooth_jet sm 1).pow 2).const_mul m
  have h := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (c.intervalIntegrable ..) (d.intervalIntegrable ..) pt
  rw [intervalIntegral.integral_const_mul] at h
  change _ ≤ m * jetEn 1 f at h
  unfold m at h
  linarith only [h]

private theorem root_product {K Y : ℝ} (hk : 0 ≤ K) (hy : 0 ≤ Y) :
    2 * K * Real.sqrt (K*Y) ≤ K^3 + Y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hk hy)]
  nlinarith only [sq_nonneg (K^3-Y)]

theorem average_stress_lower {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) {B : ℝ} (hb : jetEn 1 f ≤ B) :
    -B^3 / period ≤ average (stress f) := by
  have c : Continuous (fun x => (iteratedDeriv 2 f x)^2) := (smooth_jet sm 2).pow 2
  have d : Continuous (fun x => (iteratedDeriv 1 f x)^4 / 2) :=
    ((smooth_jet sm 1).pow 4).div_const 2
  have h := (first_jet_fourth_integral sm per).trans
    (root_product (jetEn_nonneg 1 f) (jetEn_nonneg 2 f))
  have h₁ := jetEn_nonneg 1 f
  have h₂ := jetEn_nonneg 2 f
  have hp : (jetEn 1 f)^3 ≤ B^3 := pow_le_pow_left₀ h₁ hb 3
  unfold average stress
  apply div_le_div_of_nonneg_right _ period_pos.le
  rw [intervalIntegral.integral_sub (c.intervalIntegrable ..) (d.intervalIntegrable ..),
    intervalIntegral.integral_div]
  unfold jetEn at h h₁ h₂ hp
  linarith only [h, h₂, hp, pow_nonneg h₁ 3]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.first_jet_fourth_integral
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.average_stress_lower
