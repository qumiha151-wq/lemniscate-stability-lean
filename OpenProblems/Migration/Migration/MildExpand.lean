import Migration.KernelFinal

noncomputable section
open Set MeasureTheory AddCircle TopologicalSpace
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes
set_option backward.isDefEq.respectTransparency false

private theorem wave_reflect (n : ℤ) (x y : ℝ) :
    Field.wave n y = Field.wave n x * Field.wave (-n) (x-y) := by
  unfold Field.wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem op_mode {f : ℝ → ℂ} (per : Function.Periodic f period)
    (x : ℝ) (n : ℤ) (a : ℂ) :
    op (fun y => a * Field.wave n y) f x = a * coeff f n * Field.wave n x := by
  let G := fun y => Field.wave (-n) y * f y
  have pg : Function.Periodic G period := by
    intro y
    change Field.wave (-n) (y+Field.period) * f (y+period) = Field.wave (-n) y * f y
    simp only [per y, ← Field.fourier_wave, AddCircle.coe_add_period]
  have move : (∫ y in (0:ℝ)..period, G (x-y)) = (∫ y in (0:ℝ)..period, G y) := by
    rw [intervalIntegral.integral_comp_sub_left G x, sub_zero]
    simpa only [sub_add_cancel, zero_add] using pg.intervalIntegral_add_eq (x-period) 0
  have split : (fun y => a * Field.wave n y * f (x-y)) =
      fun y => a * Field.wave n x * G (x-y) := by
    funext y
    unfold G
    rw [wave_reflect n x y]
    ring
  rw [op, split, intervalIntegral.integral_const_mul, move, coeff, Field.coeff_integral,
    one_div, Complex.real_smul, Complex.real_smul]
  change ((period⁻¹:ℝ):ℂ) * (a * Field.wave n x * ∫ y in (0:ℝ)..period, G y) =
    a * (((period⁻¹:ℝ):ℂ) * ∫ y in (0:ℝ)..period, G y) * Field.wave n x
  ring

/-- The normalized convolution is the sum of the Fourier multipliers.
Only absolute summability of the kernel coefficients is required. -/
theorem expand_op {a : ℤ → ℂ} (ha : Summable (fun n => ‖a n‖)) {f : ℝ → ℂ}
    (c : Continuous f) (per : Function.Periodic f period) (x : ℝ) :
    HasSum (fun n => a n * coeff f n * Field.wave n x) (op (synth a) f x) := by
  let F : C(ℝ,ℂ) := ⟨fun y => f (x-y), c.comp (continuous_const.sub continuous_id')⟩
  let w : ℤ → C(ℝ,ℂ) := fun n =>
    ⟨fun y => a n * Field.wave n y * F y, by unfold Field.wave; fun_prop⟩
  let K : Compacts ℝ := ⟨uIcc 0 period,isCompact_uIcc⟩
  have bound (n : ℤ) : ‖(w n).restrict (K : Set ℝ)‖ ≤ ‖a n‖ * ‖F.restrict (K : Set ℝ)‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    change ‖a n * Field.wave n y * F y‖ ≤ _
    rw [norm_mul, norm_mul, Field.norm_wave, mul_one]
    exact mul_le_mul_of_nonneg_left ((F.restrict (K : Set ℝ)).norm_coe_le_norm y) (norm_nonneg _)
  have hs : Summable (fun n => ‖(w n).restrict (K : Set ℝ)‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) bound (ha.mul_right _)
  have hi := intervalIntegral.hasSum_intervalIntegral_of_summable_norm
    (a := 0) (b := period) (f := w) hs
  have sum (y : ℝ) : (∑' n, w n y) = synth a y * f (x-y) := tsum_mul_right
  simp_rw [sum] at hi
  have weighted : HasSum (fun n => op (fun y => a n * Field.wave n y) f x)
      (op (synth a) f x) := hi.const_smul period⁻¹
  simpa only [op_mode per] using weighted

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.expand_op
