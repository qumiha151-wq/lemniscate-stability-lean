import LengthGrowth.ActualFlow.ScaleStretch
import LengthGrowth.ActualFlow.ArcTruncate
import LengthGrowth.ActualFlow.ShortLocalization

/-! Exponential localization of the scaled coefficients, uniform in the moving length.
Only the bounds on the value and first derivative enter the comparison. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

variable {f : ℝ → ℝ} {L b c x M : ℝ}

private theorem shift_half (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hx : x ∈ Icc 0 L) :
    stretch L b * x ∈ Ici (x/2) := by
  rw [mem_Ici]
  linarith [mul_le_mul_of_nonneg_right (stretch_ge hL hb) hx.1]

private theorem shift_decay (hM : 0 ≤ M)
    (h : ∀ s : ℝ, 0 ≤ s → |f s| ≤ M * Real.exp (-(1/8)*s))
    (hx : 0 ≤ x) {s : ℝ} (hs : s ∈ Ici (x/2)) :
    |f s| ≤ M * Real.exp (-(1/16)*x) := by
  rw [mem_Ici] at hs
  apply (h s (by linarith)).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM

theorem scale_coeff_lip (hf : ContDiff ℝ 1 f) (hM : 0 ≤ M)
    (h₀ : ∀ s : ℝ, 0 ≤ s → |f s| ≤ M * Real.exp (-(1/8)*s))
    (h₁ : ∀ s : ℝ, 0 ≤ s → |deriv f s| ≤ M * Real.exp (-(1/8)*s))
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2) (hx : x ∈ Icc 0 L)
    (j : ℕ) (hj : j ≤ 4) :
    |(stretch L b)⁻¹ ^ j * f (stretch L b * x) -
      (stretch L c)⁻¹ ^ j * f (stretch L c * x)| ≤
        144 * M * |b-c| * Real.exp (-(1/16)*x) := by
  have hf₀ := shift_decay hM h₀ hx.1 (shift_half hL hc hx)
  have hf₁ : |f (stretch L b * x) - f (stretch L c * x)| ≤
      M * Real.exp (-(1/16)*x) * |b-c| := by
    have ht := (convex_Ici (x/2)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hf.differentiable one_ne_zero y)
      (fun y hy => by rw [Real.norm_eq_abs]; exact shift_decay hM h₁ hx.1 hy)
      (shift_half hL hc hx) (shift_half hL hb hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (stretch_shift_diff hL hx b c) (by positivity))
  have hp : |(stretch L b)⁻¹ ^ j| ≤ 16 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (stretch_inv_bound hL hb) _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans (by norm_num))
  have hq : |(stretch L b)⁻¹ ^ j - (stretch L c)⁻¹ ^ j| ≤ 128 * |b-c| :=
    (stretch_pow_lip hL hb hc j hj).trans
      (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hL) (by norm_num))
  rw [show (stretch L b)⁻¹ ^ j * f (stretch L b * x) -
      (stretch L c)⁻¹ ^ j * f (stretch L c * x) =
      (stretch L b)⁻¹ ^ j * (f (stretch L b * x) - f (stretch L c * x)) +
      ((stretch L b)⁻¹ ^ j - (stretch L c)⁻¹ ^ j) * f (stretch L c * x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hp hf₁ (abs_nonneg _) (by norm_num))
    (mul_le_mul hq hf₀ (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem core_coeff_tail (hM : 0 ≤ M)
    (h₀ : ∀ s : ℝ, 0 ≤ s → |f s| ≤ M * Real.exp (-(1/8)*s))
    (hL : 1 ≤ L) (hx : 0 ≤ x) :
    |f x - core L x * f x| ≤ M * Real.exp (-(1/128)*L) * Real.exp (-(1/16)*x) := by
  by_cases h : x ≤ L/8
  · rw [core_one hL h, one_mul, sub_self, abs_zero]
    positivity
  rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (core_le_one L x))]
  refine ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (core_nonneg L x))).trans
    (h₀ x hx)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM

/-- A single positive constant controls both the comparison with the cut reference
and the Lipschitz variation with the endpoint correction. -/
theorem scale_coeff (hf : ContDiff ℝ 1 f) (hd : Quarter.Decays f) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {L b x : ℝ}, 1 ≤ L → |b| ≤ 1/2 → x ∈ Icc 0 L → ∀ j : ℕ, j ≤ 4 →
        |(stretch L b)⁻¹ ^ j * f (stretch L b * x) - core L x * f x| ≤
          C * (|b| + Real.exp (-(1/128)*L)) * Real.exp (-(1/16)*x)) ∧
      (∀ {L b c x : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 → x ∈ Icc 0 L → ∀ j : ℕ, j ≤ 4 →
        |(stretch L b)⁻¹ ^ j * f (stretch L b * x) -
          (stretch L c)⁻¹ ^ j * f (stretch L c * x)| ≤
          C * |b-c| * Real.exp (-(1/16)*x)) := by
  obtain ⟨A, hA⟩ := hd 0
  obtain ⟨B, hB⟩ := hd 1
  let M : ℝ := |A| + |B| + 1
  have hM : 0 < M := by unfold M; positivity
  have h₀ : ∀ s : ℝ, 0 ≤ s → |f s| ≤ M * Real.exp (-(1/8)*s) := by
    intro s hs
    have hm : A ≤ M := by unfold M; linarith [le_abs_self A, abs_nonneg B]
    simpa only [iteratedDeriv_zero] using
      (hA s hs).trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
  have h₁ : ∀ s : ℝ, 0 ≤ s → |deriv f s| ≤ M * Real.exp (-(1/8)*s) := by
    intro s hs
    have hm : B ≤ M := by unfold M; linarith [le_abs_self B, abs_nonneg A]
    simpa only [iteratedDeriv_one] using
      (hB s hs).trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
  refine ⟨144*M, by positivity, ?_, fun hL hb hc hx j hj =>
    scale_coeff_lip hf hM.le h₀ h₁ hL hb hc hx j hj⟩
  intro L b x hL hb hx j hj
  have hshift : |(stretch L b)⁻¹ ^ j * f (stretch L b * x) - f x| ≤
      144 * M * |b| * Real.exp (-(1/16)*x) := by
    simpa only [stretch, zero_div, add_zero, inv_one, one_pow, one_mul, sub_zero] using
      scale_coeff_lip hf hM.le h₀ h₁ hL hb (c := 0) (by norm_num) hx j hj
  have htail := core_coeff_tail hM.le h₀ hL hx.1
  refine (abs_sub_le _ (f x) _).trans ((add_le_add hshift htail).trans ?_)
  rw [mul_add (144*M) |b|, add_mul (144*M*|b|)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (Real.exp_pos _).le)
  linarith

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_coeff_lip
#print axioms LengthGrowth.RotatingFront.Rows.Join.core_coeff_tail
#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_coeff
