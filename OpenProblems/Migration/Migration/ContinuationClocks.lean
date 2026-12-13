import Migration.ContinuationMetricDiff

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 800000

private theorem radius_sub_log {r s R : ℝ} (hr : 0 < r) (hs : 0 < s) (lr : r ≤ R) :
    r-s ≤ R*|Real.log r-Real.log s| := by
  have h := Real.log_le_sub_one_of_pos (div_pos hs hr)
  rw [Real.log_div hs.ne' hr.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hr.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hr.ne', one_mul] at h'
  calc
    _ ≤ r * (Real.log r-Real.log s) := by linarith only [h']
    _ ≤ r * |Real.log r-Real.log s| := mul_le_mul_of_nonneg_left (le_abs_self _) hr.le
    _ ≤ R * |Real.log r-Real.log s| := mul_le_mul_of_nonneg_right lr (abs_nonneg _)

theorem radius_diff_log {r s R : ℝ} (hr : 0 < r) (hs : 0 < s) (lr : r ≤ R) (ls : s ≤ R) :
    |r-s| ≤ R*|Real.log r-Real.log s| := by
  have h := radius_sub_log hs hr ls
  rw [abs_sub_comm (Real.log s)] at h
  exact abs_le.mpr ⟨by linarith only [h],radius_sub_log hr hs lr⟩

private theorem radius_fourth {r s R d : ℝ} (hr : 0 < r) (hs : 0 < s)
    (lr : r ≤ R) (ls : s ≤ R) (hd : |r-s| ≤ R*d) : |r^4-s^4| ≤ 4*R^4*d := by
  have h₁ : r+s ≤ 2*R := by linarith
  have h₂ : r^2+s^2 ≤ 2*R^2 := by
    linarith only [pow_le_pow_left₀ hr.le lr 2,pow_le_pow_left₀ hs.le ls 2]
  have h₃ : 0 ≤ R*d := (abs_nonneg _).trans hd
  have hp := hr.trans_le lr
  rw [show r^4-s^4 = (r-s)*(r+s)*(r^2+s^2) by ring,abs_mul,abs_mul,
    abs_of_pos (add_pos hr hs),abs_of_nonneg (add_nonneg (sq_nonneg r) (sq_nonneg s))]
  calc
    _ ≤ R*d*(2*R)*(2*R^2) := mul_le_mul
      (mul_le_mul hd h₁ (add_nonneg hr.le hs.le) h₃)
      h₂ (add_nonneg (sq_nonneg r) (sq_nonneg s)) (mul_nonneg h₃ (by positivity))
    _ = _ := by ring

/-- Difference in physical elapsed time at the same native time. -/
theorem PhasePath.clock_diff {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}
    (p : PhasePath h θ) (q : PhasePath k ψ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {t R d : ℝ} (ht : 0 ≤ t)
    (lr : ∀ u ∈ Icc 0 t, radiusFromPhase r θ u ≤ R)
    (ls : ∀ u ∈ Icc 0 t, radiusFromPhase s ψ u ≤ R)
    (hd : ∀ u ∈ Icc 0 t, |radiusFromPhase r θ u - radiusFromPhase s ψ u| ≤ R*d) :
    |runTime r θ t-runTime s ψ t| ≤ t*(4*R^4*d) := by
  have cf : Continuous (fun u => radiusFromPhase r θ u ^ 4) := (p.r_cont r).pow 4
  have cg : Continuous (fun u => radiusFromPhase s ψ u ^ 4) := (q.r_cont s).pow 4
  have bd (u : ℝ) (hu : u ∈ Icc 0 t) :
      |radiusFromPhase r θ u ^ 4 - radiusFromPhase s ψ u ^ 4| ≤ 4*R^4*d :=
    radius_fourth (metric_positive hr θ u) (metric_positive hs ψ u) (lr u hu) (ls u hu) (hd u hu)
  have est := (intervalIntegral.abs_integral_le_integral_abs
    (μ:=volume) (f:=fun u => radiusFromPhase r θ u ^ 4 - radiusFromPhase s ψ u ^ 4) ht).trans
    (intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => 4*R^4*d)
      ht ((cf.sub cg).abs.intervalIntegrable ..) intervalIntegrable_const bd)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_sub (cf.intervalIntegrable ..) (cg.intervalIntegrable ..)] at est
  exact est

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.radius_diff_log
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.clock_diff
