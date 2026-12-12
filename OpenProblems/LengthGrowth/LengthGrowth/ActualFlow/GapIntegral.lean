import LengthGrowth.ActualFlow.ScaleSquare

/-! Uniform integral control by the four spatial derivatives used by the operator.
A weighted Cauchy inequality treats the Volterra term separately. -/

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

def jetEnergy (L : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..L, (v x)^2 + (deriv v x)^2 +
    (iteratedDeriv 2 v x)^2 + (iteratedDeriv 4 v x)^2

theorem jetEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) (v : ℝ → ℝ) : 0 ≤ jetEnergy L v :=
  intervalIntegral.integral_nonneg hL fun _ _ =>
    add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

private theorem five_terms (a b c d e : ℝ) :
    (|a| + |b| + |c| + |d| + e)^2 ≤
      20 * (d^2 + c^2 + b^2 + a^2) + 5/4 * e^2 := by
  have hs : (|a| + |b| + |c| + |d|)^2 ≤ 4 * (d^2 + c^2 + b^2 + a^2) := by
    linarith [sq_nonneg (|a|-|b|), sq_nonneg (|c|-|d|), sq_nonneg (|a|+|b|-|c|-|d|),
      sq_abs a, sq_abs b, sq_abs c, sq_abs d]
  linarith [sq_nonneg (4*(|a|+|b|+|c|+|d|) - e)]

theorem gap_integral_100 {L A : ℝ} (hL : 0 ≤ L)
    {v f : ℝ → ℝ} (hv : ContDiff ℝ 4 v) (hf : Continuous f)
    (hb : ∀ x ∈ Icc 0 L,
      |f x| ≤ A * (|iteratedDeriv 4 v x| + |iteratedDeriv 2 v x| + |deriv v x| + |v x| +
        Real.exp (-(1/16)*x) * (∫ y in (0:ℝ)..x, |v y|))) :
    (∫ x in (0:ℝ)..L, (f x)^2) ≤ 100 * A^2 * jetEnergy L v := by
  let J (x : ℝ) := (v x)^2 + (deriv v x)^2 + (iteratedDeriv 2 v x)^2 + (iteratedDeriv 4 v x)^2
  let V (x : ℝ) := Real.exp (-(1/16)*x) * (∫ y in (0:ℝ)..x, |v y|)
  have hJ : Continuous J := by
    have hd := hv.continuous_deriv (by norm_num)
    have h₂ := hv.continuous_iteratedDeriv 2 (by norm_num)
    have h₄ := hv.continuous_iteratedDeriv 4 (by norm_num)
    exact (((hv.continuous.pow 2).add (hd.pow 2)).add (h₂.pow 2)).add (h₄.pow 2)
  have hV : Continuous V := by
    have he : Continuous (fun x : ℝ => Real.exp (-(1/16)*x)) := by fun_prop
    exact he.mul (scale_cont v hv.continuous)
  have h₀ : (∫ x in (0:ℝ)..L, (v x)^2) ≤ jetEnergy L v := by
    apply intervalIntegral.integral_mono_on hL ((hv.continuous.pow 2).intervalIntegrable 0 L)
      (hJ.intervalIntegrable 0 L)
    intro x _
    change (v x)^2 ≤ J x
    unfold J
    linarith [sq_nonneg (deriv v x), sq_nonneg (iteratedDeriv 2 v x),
      sq_nonneg (iteratedDeriv 4 v x)]
  have h₁ : (∫ x in (0:ℝ)..L, (V x)^2) ≤ 64 * jetEnergy L v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 64))
    simpa only [V, one_mul, one_pow, mul_one] using scale_square_interval hL 1
      (hv.continuous.intervalIntegrable 0 L) ((hv.continuous.pow 2).intervalIntegrable 0 L)
  have hi := (hJ.intervalIntegrable (μ := volume) 0 L).const_mul 20
  have hj := ((hV.pow 2).intervalIntegrable (μ := volume) 0 L).const_mul (5/4)
  refine (intervalIntegral.integral_mono_on hL ((hf.pow 2).intervalIntegrable 0 L)
    ((hi.add hj).const_mul (A^2)) ?_).trans ?_
  · intro x hx
    change (f x)^2 ≤ A^2 * (20 * J x + 5/4 * (V x)^2)
    rw [← sq_abs (f x)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hb x hx) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (five_terms (iteratedDeriv 4 v x) (iteratedDeriv 2 v x) (deriv v x) (v x) (V x))
      (sq_nonneg _)
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi hj,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change A^2 * (20 * jetEnergy L v + 5/4 * (∫ x in (0:ℝ)..L, (V x)^2)) ≤ _
    exact (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 5/4)))
      (sq_nonneg _)).trans_eq (by ring)

theorem gap_integral {L A : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A)
    {v f : ℝ → ℝ} (hv : ContDiff ℝ 4 v) (hf : Continuous f)
    (hb : ∀ x ∈ Icc 0 L,
      |f x| ≤ A * (|iteratedDeriv 4 v x| + |iteratedDeriv 2 v x| + |deriv v x| + |v x| +
        Real.exp (-(1/16)*x) * (∫ y in (0:ℝ)..x, |v y|))) :
    (∫ x in (0:ℝ)..L, (f x)^2) ≤ 512 * A^2 * jetEnergy L v := by
  have hl := zero_le_one.trans hL
  exact (gap_integral_100 hl hv hf hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hA 2)) (jetEnergy_nonneg hl v))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.jetEnergy_nonneg
#print axioms LengthGrowth.RotatingFront.Rows.Join.gap_integral_100
#print axioms LengthGrowth.RotatingFront.Rows.Join.gap_integral
