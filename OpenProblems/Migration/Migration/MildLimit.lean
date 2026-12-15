import Migration.KernelFinal

open Set Filter AddCircle
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes

variable {f : ℝ → ℂ}

theorem smooth_abs (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) :
    Summable (fun n : ℤ => ‖coeff f n‖) := by
  simpa only [Weighted.weight, pow_zero, one_mul] using Weighted.phase_coeff_moment 0 f per sm

/-- Fourier inversion with the physical normalization and any real label. -/
theorem smooth_series (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) (x : ℝ) :
    HasSum (fun n : ℤ => coeff f n * Field.wave n x) (f x) := by
  have ha := smooth_abs sm per
  have hsum : Summable (fun n : ℤ => coeff f n * Field.wave n x) :=
    (show Summable (fun n : ℤ => ‖coeff f n * Field.wave n x‖) by
      simpa only [norm_mul, Field.norm_wave, mul_one] using ha).of_norm
  suffices eq : f x = synth (coeff f) x by
    rw [eq]
    exact hsum.hasSum
  let _ : Fact (0 < period) := ⟨period_pos⟩
  have ends : f 0 = f period := by simpa only [zero_add] using (per 0).symm
  let F : C(AddCircle period,ℂ) :=
    ⟨liftIco period 0 f, liftIco_zero_continuous ends sm.continuous.continuousOn⟩
  have cf (n : ℤ) : fourierCoeff F n = coeff f n := by
    change fourierCoeff (liftIco period 0 f) n = fourierCoeffOn period_pos f n
    convert! (fourierCoeff_liftIco_eq (T:=period) (a:=0) f n) using 2
    simp
  have hs : Summable (fourierCoeff F) := by
    rw [show fourierCoeff F = coeff f from funext cf]
    exact ha.of_norm
  have ps : Function.Periodic (fun y => f y - synth (coeff f) y) period := per.sub (synth_per ha)
  obtain ⟨y, hy, eq⟩ := ps.exists_mem_Ico₀ period_pos x
  apply sub_eq_zero.mp
  refine eq.trans (sub_eq_zero.mpr ?_)
  have inv := (has_pointwise_sum_fourier_series_of_summable hs (y : AddCircle period)).tsum_eq.symm
  change liftIco period 0 f (y : AddCircle period) =
    (∑' n : ℤ, fourierCoeff F n • fourier n (y : AddCircle period)) at inv
  rw [liftIco_zero_coe_apply hy] at inv
  simpa only [cf, smul_eq_mul, Field.fourier_wave, synth] using inv

/-- The damped Fourier sum tends to the original data at the initial time. -/
theorem initial_limit (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) (x : ℝ) :
    Tendsto (fun δ : ℝ => ∑' n : ℤ,
      (Real.exp (-δ*(n:ℝ)^4):ℂ) * (coeff f n * Field.wave n x)) (𝓝[>] 0) (𝓝 (f x)) := by
  let g := fun (n : ℤ) (δ : ℝ) =>
    (Real.exp (-δ*(n:ℝ)^4) : ℂ) * (coeff f n * Field.wave n x)
  have hc : ContinuousOn (fun δ => ∑' n, g n δ) (Ici 0) := by
    apply continuousOn_tsum (f := g) _ (smooth_abs sm per)
    · intro n δ hδ
      unfold g
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), norm_mul, Field.norm_wave, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (by positivity)))
    · intro n
      unfold g
      fun_prop
  have eq : (∑' n, g n 0) = f x := by
    simpa only [g, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using
      (smooth_series sm per x).tsum_eq
  have h := ((hc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  rw [eq] at h
  exact h

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.smooth_abs
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.smooth_series
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.initial_limit
