import Migration.ClockworkFinal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Tail estimates for the squared fourth-order heat multiplier. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
set_option maxHeartbeats 650000

theorem tail_integrable (n : ℕ) :
    IntegrableOn (fun x : ℝ => x^n * Real.exp (-2*x^4)) (Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (n:ℝ)) (p := ((4:ℕ):ℝ)) (b := 2)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num) (by norm_num)
  simp only [Real.rpow_natCast] at h
  exact h.mono_set (Ioi_subset_Ioi (by norm_num))

theorem tail_cubic :
    (∫ x in Ioi (1:ℝ), x^3 * Real.exp (-2*x^4)) = Real.exp (-2) / 8 := by
  let f := fun x : ℝ => -(Real.exp (-2*x^4)) / 8
  have hd (x : ℝ) (_ : x ∈ Ici (1:ℝ)) : HasDerivAt f (x^3 * Real.exp (-2*x^4)) x := by
    apply (((((hasDerivAt_id' x).pow 4).const_mul (-2)).exp.neg).div_const 8).congr_deriv
    simp only [Pi.pow_apply]
    ring
  have h : Tendsto (fun x : ℝ => 2*x^4) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide))
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa only [Function.comp_def,← neg_mul,neg_zero,zero_div,f] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).neg.div_const (8:ℝ)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (tail_integrable 3) hf]
  simp [f,neg_div]

theorem tail_bound {n : ℕ} (hn : n ≤ 3) :
    (∫ x in Ioi (1:ℝ), x^n * Real.exp (-2*x^4)) ≤ 1/56 := by
  have h : (7:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  calc
    _ ≤ ∫ x in Ioi (1:ℝ), x^3 * Real.exp (-2*x^4) :=
      setIntegral_mono_on (tail_integrable n) (tail_integrable 3) measurableSet_Ioi
        (fun _ hx => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx.out.le hn)
          (Real.exp_pos _).le)
    _ ≤ _ := by
      rw [tail_cubic,Real.exp_neg,← one_div,div_le_iff₀ (by norm_num : (0:ℝ) < 8),
        div_le_iff₀ (Real.exp_pos _)]
      linarith

theorem tail_zero : (∫ x in Ioi (1:ℝ), Real.exp (-2*x^4)) ≤ 1/56 := by
  simpa only [pow_zero,one_mul] using tail_bound (n := 0) (by decide)

theorem tail_two : (∫ x in Ioi (1:ℝ), x^2 * Real.exp (-2*x^4)) ≤ 1/56 :=
  tail_bound (by decide)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.tail_integrable
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.tail_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.tail_two
