import Migration.ContinuationForcingJet

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 900000

private theorem abs_part_diff {g : ℝ → ℝ} (cg : Continuous g)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |∫ y in (0:ℝ)..x, g y| ≤ ∫ y in (0:ℝ)..period, |g y| := by
  exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
    (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun y => abs_nonneg (g y)) (cg.abs.intervalIntegrable ..))

private theorem diff_avg_bound {g : ℝ → ℝ} (cg : Continuous g) {B : ℝ}
    (bound : ∀ x ∈ Icc (0:ℝ) period, |g x| ≤ B) :
    |average g| ≤ B := by
  have r := (intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := g) period_pos.le).trans
    (intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => B)
      period_pos.le (cg.abs.intervalIntegrable ..) intervalIntegrable_const bound)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at r
  rw [average,abs_div,abs_of_pos period_pos,div_le_iff₀ period_pos]
  exact r

private theorem diff_centered_part {g : ℝ → ℝ} (cg : Continuous g) {B : ℝ}
    (bound : (∫ y in (0:ℝ)..period, |g y|) ≤ B)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |∫ y in (0:ℝ)..x, g y - average g| ≤ 2*B := by
  have av : |average g| ≤ B/period := by
    rw [average, abs_div, abs_of_pos period_pos]
    exact div_le_div_of_nonneg_right
      ((intervalIntegral.abs_integral_le_integral_abs period_pos.le).trans bound) period_pos.le
  have aux : |x * average g| ≤ B := by
    rw [abs_mul,abs_of_nonneg hx.1]
    calc
      _ ≤ period*(B/period) := mul_le_mul hx.2 av (abs_nonneg _) period_pos.le
      _ = B := mul_div_cancel₀ _ period_pos.ne'
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  apply (abs_sub ..).trans
  linarith only [(abs_part_diff cg x hx).trans bound,aux]

private theorem avg_sub_diff {u v : ℝ → ℝ} (cu : Continuous u) (cv : Continuous v) :
    average (u-v) = average u - average v := by
  simp only [average,Pi.sub_apply]
  rw [intervalIntegral.integral_sub (cu.intervalIntegrable ..) (cv.intervalIntegrable ..),sub_div]

/-- Bounds the difference of the mean-zero primitives by a full-period L¹ norm. -/
theorem centered_stress_l1 {f g : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |(integralStress f x - average (integralStress f)) -
      (integralStress g x - average (integralStress g))| ≤
      4*(∫ y in (0:ℝ)..period, |stress f y - stress g y|) := by
  have cf := continuous_stress (sf.of_le (by decide))
  have cg := continuous_stress (sg.of_le (by decide))
  let M := ∫ y in (0:ℝ)..period, |stress f y - stress g y|
  have bound (z : ℝ) (hz : z ∈ Icc 0 period) :
      |(integralStress f - integralStress g) z| ≤ 2*M := by
    apply le_trans _ (diff_centered_part (cf.sub cg) (by exact le_rfl) z hz)
    apply le_of_eq
    congr 1
    rw [Pi.sub_apply, integralStress, integralStress, ←intervalIntegral.integral_sub
      (f:=fun y => stress f y-average (stress f)) (g:=fun y => stress g y-average (stress g))
      ((cf.sub continuous_const).intervalIntegrable ..)
      ((cg.sub continuous_const).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [Pi.sub_apply,avg_sub_diff cf cg]
    ring
  have av := diff_avg_bound ((integralStress_cont sf).sub (integralStress_cont sg)) bound
  have eq := avg_sub_diff (integralStress_cont sf) (integralStress_cont sg)
  rw [show integralStress f x - average (integralStress f) -
      (integralStress g x - average (integralStress g)) =
      (integralStress f - integralStress g) x - average (integralStress f - integralStress g)
      by rw [eq,Pi.sub_apply]; ring]
  apply (abs_sub ..).trans
  change _ ≤ 4*M
  linarith only [bound x hx,av]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.centered_stress_l1

