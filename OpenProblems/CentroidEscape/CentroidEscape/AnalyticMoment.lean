import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A projected moment on the limiting half-turn. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace CentroidEscape.Analytic

/-- The first projected moment has the cosine-square limit. Only the products
need to be interval integrable. Neither sequence needs to be differentiable. -/
theorem projected_moment {y r : ℕ → ℝ → ℝ} {c : ℝ}
    (integrable : ∀ n, IntervalIntegrable (fun x => y n x * r n x) volume (-(Real.pi/2)) (Real.pi/2))
    (bound : ∀ n, ∀ x ∈ Icc (-(Real.pi/2)) (Real.pi/2), |r n x| ≤ 1)
    (hy : TendstoUniformlyOn y (fun x => c * Real.cos x) atTop (Icc (-(Real.pi/2)) (Real.pi/2)))
    (hr : TendstoUniformlyOn r Real.cos atTop (Icc (-(Real.pi/2)) (Real.pi/2))) :
    Tendsto (fun n => ∫ x in -(Real.pi/2)..(Real.pi/2), y n x * r n x)
      atTop (𝓝 (c * Real.pi / 2)) := by
  have half : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have val : (∫ x in -(π/2)..(π/2), c * cos x ^ 2) = c * π / 2 := by
    rw [intervalIntegral.integral_const_mul,integral_cos_sq,cos_neg,cos_pi_div_two]
    ring
  have regular : IntervalIntegrable (fun x => c * cos x ^ 2) volume (-(π/2)) (π/2) :=
    (continuous_const.mul (continuous_cos.pow 2)).intervalIntegrable _ _
  rw [← val]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / ((2 + |c|) * π)
  have pos : 0 < δ := by unfold δ; positivity
  have small : (δ + |c| * δ) * π < ε := by
    calc
      _ < ((2 + |c|) * π) * δ := by linarith only [mul_pos pos pi_pos]
      _ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hy) δ pos,
    (Metric.tendstoUniformlyOn_iff.mp hr) δ pos] with n yn rn
  rw [Real.dist_eq,← intervalIntegral.integral_sub (integrable n) regular,← Real.norm_eq_abs]
  have len : |π/2 - -(π/2)| = π := by
    rw [abs_of_nonneg (sub_nonneg.mpr half)]
    ring
  rw [← len] at small
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const _) small
  intro x hx
  rw [uIoc_of_le half] at hx
  have mem : x ∈ Icc (-(π/2)) (π/2) := ⟨hx.1.le,hx.2⟩
  have yy : |y n x - c * cos x| ≤ δ := by
    rw [← Real.dist_eq,dist_comm]
    exact (yn x mem).le
  have rr : |r n x - cos x| ≤ δ := by
    rw [← Real.dist_eq,dist_comm]
    exact (rn x mem).le
  have cc : |c * cos x| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)
  rw [Real.norm_eq_abs,
    show y n x * r n x - c * cos x ^ 2 =
      (y n x - c * cos x) * r n x + c * cos x * (r n x - cos x) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul (c * cos x)]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (bound n x mem)).trans yy)
    (mul_le_mul cc rr (abs_nonneg _) (abs_nonneg _))

end CentroidEscape.Analytic

#print axioms CentroidEscape.Analytic.projected_moment
