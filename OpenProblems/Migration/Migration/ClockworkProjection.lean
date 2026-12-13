import Migration.FluxFinal

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open Flow PhysicalModes GeometricRate ProjectedAngle
set_option backward.isDefEq.respectTransparency false

/-- Removing the mean direction loses at most its squared norm in mean speed. -/
private theorem mean_lower {f : ℝ → ℝ} {g : ℂ} (cf : Continuous f)
    (avg : (period:ℂ)*g = ∫ x in (0:ℝ)..period, direction (f x)) :
    period * (1-‖g‖^2) ≤ ∫ x in (0:ℝ)..period, ‖direction (f x)-g‖ := by
  have ch : Continuous (fun x => ‖direction (f x) - g‖) :=
    (((Complex.continuous_ofReal.comp cf).mul continuous_const).cexp.sub continuous_const).norm
  calc
    _ = ∫ x in (0:ℝ)..period, (1-‖g‖^2)/2 + (1/2)*‖direction (f x)-g‖^2 := by
      rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1-‖g‖^2)/2)
        (g := fun x => (1/2)*‖direction (f x)-g‖^2) (continuous_const.intervalIntegrable ..)
        (((ch.pow 2).const_mul (1/2)).intervalIntegrable ..), intervalIntegral.integral_const_mul,
        mean_variance cf avg, intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on period_pos.le
        ((continuous_const.add ((ch.pow 2).const_mul _)).intervalIntegrable ..)
        (ch.intervalIntegrable ..) ?_
      intro x _
      have e := abs_norm_sub_norm_le (direction (f x)-g) (direction (f x))
      rw [unit_direction, sub_right_comm, sub_self, zero_sub, norm_neg] at e
      have q := pow_le_pow_left₀ (abs_nonneg _) e 2
      rw [sq_abs] at q
      linarith only [q]

theorem lower_launch (P : Panel) {s : ℝ} (hs : s ∈ Icc 0 P.S)
    (hg : ‖centreDir P.f s‖ ≤ 1/100) :
    period * P.ρ s * (9999/10000) ≤ HeightWeight.moment 0 (P.orbit s 0) := by
  have cf : Continuous (P.f s) := P.sf.continuous.comp (continuous_const.prodMk continuous_id)
  have un (x : ℝ) : speed (P.orbit s 0) x = P.run.r s := by
    rw [P.launch_position hs, ← show (P.Y ∘ P.run.χ) s = P.Y s from
      congrArg P.Y (P.same hs)]
    exact P.run.data.equal_speed s x
  have len := P.run.data.length s
  simp only [projectedSpeed, centreDir, Function.comp_apply, P.same hs] at len
  simp only [HeightWeight.moment, zero_mul, Real.exp_zero, one_mul, un,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [mul_comm period (P.run.r s), len, intervalIntegral.integral_const_mul]
  have b : 9999/10000 ≤ 1-‖centreDir P.f s‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hg 2]
  rw [mul_comm period (P.ρ s), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left b period_pos.le).trans
    (mean_lower cf (centre_avg P.f s))) (P.hr s hs).le

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.lower_launch
