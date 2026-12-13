import Migration.ContinuationDriftPoint
import Migration.ContinuationMean

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open GeometricRate

theorem energy_point {f g : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period)
    (hd : phaseEnergy (f-g) ≤ e^2) (x : ℝ) :
    |f x - g x| ≤ 2*e ∧ |iteratedDeriv 1 f x-iteratedDeriv 1 g x| ≤ 2*e := by
  have pu : Function.Periodic (f-g) period := fun y => by simp only [Pi.sub_apply,pf y,pg y]
  have a := phase_sup_energy_three (f:=f-g) (sf.sub sg) pu x
  rw [subtract_jet sf sg,Pi.sub_apply] at a
  unfold phaseEnergy at hd
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [a, hd, sq_nonneg (iteratedDeriv 1 f x - iteratedDeriv 1 g x), sq_nonneg e]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [a,hd,sq_nonneg (f x-g x),sq_nonneg e]

private theorem factor_bounds {B : ℝ} (hb : 1 ≤ B) {f : ℝ → ℝ}
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (hf : jetEn 1 f + jetEn 2 f ≤ B) (x : ℝ) (hx : x∈Icc 0 period) :
    |iteratedDeriv 1 f x| ≤ B ∧ |integralStress f x-average (integralStress f)| ≤ 16*B^3 := by
  have f₁ : jetEn 1 f ≤ B := by linarith only [hf,jetEn_nonneg 2 f]
  have f₂ : jetEn 2 f ≤ B := by linarith only [hf,jetEn_nonneg 1 f]
  constructor
  · apply le_of_sq_le_sq _ (zero_le_one.trans hb)
    rw [sq_abs]
    have a := first_jet_young sf pf x hx 1 zero_le_one
    nlinarith only [a,hf,hb]
  · apply (centered_stress_bound sf pf hb f₁ x hx).trans
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hb f₂) (sq_nonneg B)]

theorem drift_bounds {B e : ℝ} (hb : 1 ≤ B) (he : 0 ≤ e) {f g : ℝ → ℝ}
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period)
    (hf : jetEn 1 f + jetEn 2 f ≤ B) (hg : jetEn 1 g + jetEn 2 g ≤ B)
    (hd : phaseEnergy (f-g) ≤ e^2) (x : ℝ) (hx : x∈Icc 0 period) :
    ‖drift g x‖ ≤ 17*B^3 ∧ ‖drift f x-drift g x‖ ≤ 49*B^3*e := by
  have bp := zero_lt_one.trans_le hb
  obtain ⟨dg,ag⟩ := factor_bounds hb sg pg hg x hx
  have hw := drift_factor_norm hb ag dg
  constructor
  · unfold drift
    rw [norm_mul,dir_unit,mul_one]
    exact hw
  obtain ⟨h0,h1⟩ := energy_point he sf pf sg pg hd x
  have pu : Function.Periodic (f-g) period := fun y => by simp only [Pi.sub_apply,pf y,pg y]
  have de := (phaseEnergy_controls (f:=f-g) (sf.sub sg) pu).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
  refine drift_product_diff hb he (drift_factor_diff hb he ?_
    (factor_bounds hb sf pf hf x hx).1 dg h1) hw h0
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (centered_stress_lipschitz_strong hb sf pf sg pg hf hg x hx).trans
  have a := mul_le_mul_of_nonneg_left de (show 0 ≤ 64*B^3 by positivity)
  have b := mul_nonneg (mul_nonneg (pow_nonneg bp.le 3) (sub_nonneg.mpr hb)) (sq_nonneg e)
  linarith only [a,b, mul_nonneg (pow_nonneg bp.le 3) (sq_nonneg e)]

theorem mean_norm_bound {f : ℝ → ℂ} {M : ℝ} (c : Continuous f)
    (bd : ∀ x∈Icc 0 period, ‖f x‖ ≤ M) : ‖meanX f‖ ≤ M := by
  rw [meanX,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos period_pos,div_le_iff₀ period_pos]
  apply (intervalIntegral.norm_integral_le_integral_norm period_pos.le).trans
  have a := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (c.norm.intervalIntegrable ..) intervalIntegrable_const bd
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at a

/-- The averaged velocity is locally Lipschitz in the phase energy norm.
There is no dependence on pointwise bounds for the third jet. -/
theorem mean_velocity_bounds {B e : ℝ} (hb : 1 ≤ B) (he : 0 ≤ e) {f g : ℝ → ℝ}
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period)
    (hf : jetEn 1 f + jetEn 2 f ≤ B) (hg : jetEn 1 g + jetEn 2 g ≤ B)
    (hd : phaseEnergy (f-g) ≤ e^2) :
    ‖meanX (velocity g)‖ ≤ 17*B^3 ∧
    ‖meanX (velocity f)-meanX (velocity g)‖ ≤ 49*B^3*e := by
  have a := drift_bounds hb he sf pf sg pg hf hg hd
  have eq (v : ℝ → ℝ) (sv : ContDiff ℝ ∞ v) (pv : Function.Periodic v period) :
      meanX (velocity v) = meanX (drift v) := by
    unfold meanX
    rw [integral_velocity_drift sv pv]
  rw [eq f sf pf,eq g sg pg]
  refine ⟨mean_norm_bound (drift_cont sg) (fun x hx => (a x hx).1),?_⟩
  have diff : meanX (drift f)-meanX (drift g) = meanX (drift f-drift g) := by
    unfold meanX
    simp only [Pi.sub_apply,←sub_div, intervalIntegral.integral_sub
      ((drift_cont sf).intervalIntegrable ..) ((drift_cont sg).intervalIntegrable ..)]
  rw [diff]
  exact mean_norm_bound ((drift_cont sf).sub (drift_cont sg)) (fun x hx => (a x hx).2)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.energy_point
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.mean_velocity_bounds
