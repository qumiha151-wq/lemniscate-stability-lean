import LengthGrowth.ActualFlow.ScaleEndRows

/-! A relative-length bound. The loss of one spatial factor in the
mean-value theorem is absorbed by the exponential profile decay. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 800000

theorem scale_coeff_ratio {f : ℝ → ℝ} {M L b c x : ℝ} (hf : ContDiff ℝ 1 f) (hM : 0 ≤ M)
    (h₀ : ∀ s : ℝ, 0 ≤ s → |f s| ≤ M * Real.exp (-(1/8)*s))
    (h₁ : ∀ s : ℝ, 0 ≤ s → |deriv f s| ≤ M * Real.exp (-(1/8)*s))
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2) (hx : x ∈ Icc 0 L)
    (j : ℕ) (hj : j ≤ 4) :
    |(stretch L b)⁻¹ ^ j * f (stretch L b * x) -
      (stretch L c)⁻¹ ^ j * f (stretch L c * x)| ≤ 384 * M * (|b-c|/L) := by
  have hpos := hx.1
  have hs {d : ℝ} (hd : |d| ≤ 1/2) : stretch L d*x ∈ Ici (x/2) := by
    rw [mem_Ici]
    linarith [mul_le_mul_of_nonneg_right (stretch_ge hL hd) hpos]
  have hval : |f (stretch L c*x)| ≤ M := by
    have ht := mul_nonneg (stretch_pos hL hc).le hpos
    exact (h₀ _ ht).trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (by linarith)))
  have hd : ∀ y ∈ Ici (x/2), ‖deriv f y‖ ≤ M * Real.exp (-(x/16)) := by
    intro y hy
    rw [mem_Ici] at hy
    rw [Real.norm_eq_abs]
    exact (h₁ y (by linarith)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hM)
  have hdiff := (convex_Ici (x/2)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hf.differentiable one_ne_zero y) hd (hs hc) (hs hb)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_mul, abs_mul, stretch_diff hL,
    abs_of_nonneg hpos] at hdiff
  have hexp : x * Real.exp (-(x/16)) ≤ 16 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (x/16)]
  have hshift : |f (stretch L b*x) - f (stretch L c*x)| ≤ 16*M*(|b-c|/L) := by
    exact hdiff.trans (by
      calc
        _ = (M*(|b-c|/L)) * (x * Real.exp (-(x/16))) := by ring
        _ ≤ (M*(|b-c|/L)) * 16 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring)
  have hp : |(stretch L b)⁻¹ ^ j| ≤ 16 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (stretch_inv_bound hL hb) _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans (by norm_num))
  rw [show (stretch L b)⁻¹ ^ j * f (stretch L b * x) -
      (stretch L c)⁻¹ ^ j * f (stretch L c * x) =
      (stretch L b)⁻¹ ^ j * (f (stretch L b * x) - f (stretch L c * x)) +
      ((stretch L b)⁻¹ ^ j - (stretch L c)⁻¹ ^ j) * f (stretch L c * x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hp hshift (abs_nonneg _) (by norm_num))
    (mul_le_mul (stretch_pow_lip hL hb hc j hj) hval (abs_nonneg _) (by positivity))).trans_eq
    (by ring)

theorem end_rows_ratio {a : Profile} (h : Matching.Front a) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ x ∈ Icc (0:ℝ) L, ∀ j : ℕ, j ≤ 1 →
      |iteratedDeriv j (truncated a (L+b)) (stretch L b*x) -
        iteratedDeriv j (truncated a (L+c)) (stretch L c*x)| ≤ D * (|b-c|/L) := by
  obtain ⟨C,hC,hj⟩ := front_jet_decay h
  have hk : ContDiff ℝ 2 a.k := contDiff_infty.mp a.smooth.1 2
  have hf : ContDiff ℝ 1 (fun s => a.k s - 1) := (hk.of_le (by norm_num)).sub contDiff_const
  have hg : ContDiff ℝ 1 (deriv a.k) := hk.deriv'
  have h₀ := hj 0 (by decide)
  have h₁ := hj 1 (by decide)
  have h₂ := hj 2 (by decide)
  rw [iteratedDeriv_zero] at h₀
  rw [iteratedDeriv_one, deriv_sub_const_fun] at h₁
  rw [show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_sub_const_fun] at h₂
  let N : ℝ := 4^4 * (1 + bound)
  have hN : 0 ≤ N := by have := bound_nonneg; unfold N; positivity
  refine ⟨(N+1)*(384*C), by positivity, fun {L b c} hL₂ hb hc x hx j hj₁ => ?_⟩
  have hL : 1 ≤ L := by linarith
  have hu := scale_coeff_ratio hf hC.le h₀ (by rw [deriv_sub_const_fun]; exact h₁) hL hb hc hx
  have he : |core L x| ≤ 1 := by rw [abs_of_nonneg (core_nonneg L x)]; exact core_le_one _ _
  interval_cases j
  · have h₃ := hu 0 (by decide)
    simp only [pow_zero,one_mul] at h₃
    rw [iteratedDeriv_zero, iteratedDeriv_zero, truncated, truncated,
      core_stretch hL hb, core_stretch hL hc, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    refine ((mul_le_of_le_one_left (abs_nonneg _) he).trans h₃).trans ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hN)) (by positivity)
  · have h₃ := hu 1 (by decide)
    have h₄ := scale_coeff_ratio hg hC.le h₁ h₂ hL hb hc hx 0 (by decide)
    simp only [pow_one] at h₃
    simp only [pow_zero,one_mul] at h₄
    have hd : |deriv (core L) x| ≤ N := by
      have hr := core_jet_bound hL (i := 1) (by decide) x
      rwa [iteratedDeriv_one, deriv_sub_const_fun] at hr
    rw [iteratedDeriv_one, iteratedDeriv_one, truncated_stretch_deriv a hL hb,
      truncated_stretch_deriv a hL hc, add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (core L x)]
    exact (add_le_add (mul_le_mul hd h₃ (abs_nonneg _) hN)
      ((mul_le_of_le_one_left (abs_nonneg _) he).trans h₄)).trans_eq (by ring)

#print axioms scale_coeff_ratio
#print axioms end_rows_ratio

end LengthGrowth.RotatingFront.Rows.Join
