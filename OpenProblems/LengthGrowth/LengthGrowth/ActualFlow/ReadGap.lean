import LengthGrowth.ActualFlow.GapPoint

/-! The affine gap identity for arbitrary scalar functions of space.
The derivative identities preserve the default value at points of
nondifferentiability. Continuity is needed only for the integral estimates. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
open Quarter Matching Real
set_option maxHeartbeats 750000

theorem physical_deriv_any {m : ℝ} (hm : 0 < m) (v : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (physical m v) (m*x) = m⁻¹ ^ n * iteratedDeriv n v x := by
  have hd (j : ℕ) : iteratedDeriv j (physical m v) =
      fun y => m⁻¹ ^ j * iteratedDeriv j v (m⁻¹*y) := by
    induction j with
    | zero =>
      funext y
      simp only [iteratedDeriv_zero, physical, div_eq_inv_mul, pow_zero, one_mul]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      funext y
      rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, pow_succ, mul_assoc]
  simp only [hd n, inv_mul_cancel_left₀ hm.ne']

theorem far_scaled_any {m : ℝ} (hm : 0 < m) (v : ℝ → ℝ) (ω x : ℝ) :
    farOperator ω (physical m v) (m*x) - farOperator ω v x =
      -(m⁻¹ ^ 4 - 1) * iteratedDeriv 4 v x -
      5/2 * (m⁻¹ ^ 2 - 1) * iteratedDeriv 2 v x -
      ω * (m⁻¹ - 1) * deriv v x := by
  have a := physical_deriv_any hm v 4 x
  have b := physical_deriv_any hm v 2 x
  have c := physical_deriv_any hm v 1 x
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, pow_one] at a b c ⊢
  rw [farOperator, farOperator, a, b, c, physical, mul_div_cancel_left₀ _ hm.ne']
  ring

variable {a : Profile} {L b c x C : ℝ} {v : ℝ → ℝ}

theorem scaled_exact_any (h : Matching.Front a) (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (v : ℝ → ℝ) (hx : 0 ≤ x) :
    let m := stretch L b
    linearized a.k (physical m v) (m*x) - farOperator a.w (physical m v) (m*x) =
      scaledLower a L b v x := by
  have hm := stretch_pos hL hb
  have h₁ := physical_deriv_any hm v 1 x
  simp only [iteratedDeriv_one, pow_one] at h₁
  dsimp only
  rw [lower_exact h _ (mul_nonneg hm.le hx), lowerAction, scaledLower, lowerAction,
    scaled_integral (stretch L b) x, physical_deriv_any hm v 2, h₁]
  simp only [physical, mul_div_cancel_left₀ _ hm.ne', scaledRow, dilatedKernel, pow_zero, pow_one]
  simp_rw [mul_assoc (stretch L b)]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem gap_formula_any (h : Matching.Front a) (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (v : ℝ → ℝ) (hx : 0 ≤ x) :
    scaleGap a L b v x = highChange a L b v x + (scaledLower a L b v x - cutLower a L v x) := by
  unfold scaleGap referenceOp highChange
  rw [cut_exact h v L hx, ← scaled_exact_any h hL hb v hx]
  have e := far_scaled_any (stretch_pos hL hb) v a.w x
  dsimp only
  linarith only [e]

private theorem combine_read_gap (hL : 1 ≤ L) (hx : 0 ≤ x)
    {q r δ z : ℝ} (hz : 0 ≤ z) (hδ : z ≤ δ)
    (h₁ : |q| ≤ 512*(1+|a.w|)*(z/L)*highSize v x)
    (h₂ : |r| ≤ C * δ * jetMajorant v x) :
    |q + r| ≤ gapConstant a C * δ * jetMajorant v x := by
  have hi : 0 ≤ highSize v x := by unfold highSize; positivity
  have hd := (div_le_self hz hL).trans hδ
  rw [gapConstant, add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
      (high_majorant hx v) hi (mul_nonneg (by positivity) (hz.trans hδ)))) h₂)

theorem LocalControl.gap_continuous (H : LocalControl a C) (h : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hv : Continuous v) (hx : x ∈ Icc 0 L) :
    |scaleGap a L b v x| ≤ gapConstant a C * nearScale L b * jetMajorant v x := by
  rw [gap_formula_any h hL hb v hx.1]
  exact combine_read_gap hL hx.1 (abs_nonneg b) (le_add_of_nonneg_right (exp_pos _).le)
    (high_change a hL hb v x)
    (H.lower_bound (nearScale_pos L b).le hx.1 (H.lower hL hb hv hx))

theorem LocalControl.gap_lip_continuous (H : LocalControl a C) (h : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hv : Continuous v) (hx : x ∈ Icc 0 L) :
    |scaleGap a L b v x - scaleGap a L c v x| ≤
      gapConstant a C * |b-c| * jetMajorant v x := by
  rw [gap_formula_any h hL hb v hx.1, gap_formula_any h hL hc v hx.1,
    add_sub_add_comm, sub_sub_sub_cancel_right]
  exact combine_read_gap hL hx.1 (abs_nonneg _) le_rfl (high_lip a hL hb hc v x)
    (H.lower_bound (abs_nonneg _) hx.1 (H.lower_lip hL hb hc hv hx))

#print axioms physical_deriv_any
#print axioms far_scaled_any
#print axioms scaled_exact_any
#print axioms gap_formula_any
#print axioms LocalControl.gap_continuous
#print axioms LocalControl.gap_lip_continuous

end LengthGrowth.RotatingFront.Rows.Join
