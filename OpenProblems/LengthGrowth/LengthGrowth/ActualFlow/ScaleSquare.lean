import LengthGrowth.ActualFlow.ScaleKernel

/-! A uniform square-integral estimate for a Volterra majorant.
The constant 64 comes from the first moment of exp(-x/8) on the positive half-line. -/

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

theorem scale_cont (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun x => ∫ y in (0:ℝ)..x, |f y|) :=
  intervalIntegral.continuous_primitive hf.abs.intervalIntegrable 0

variable {f : ℝ → ℝ} {L : ℝ}

theorem scale_cauchy {x : ℝ} (hx : 0 ≤ x)
    (hf : IntervalIntegrable f volume 0 x)
    (hs : IntervalIntegrable (fun y => (f y)^2) volume 0 x) :
    (∫ y in (0:ℝ)..x, |f y|)^2 ≤ x * (∫ y in (0:ℝ)..x, (f y)^2) := by
  rcases hx.eq_or_lt with rfl | hp
  · simp
  let M := ∫ y in (0:ℝ)..x, |f y|
  have hc : IntervalIntegrable (fun _ => M^2) volume 0 x := intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on hx (hf.abs.const_mul (2*x*M))
    ((hs.const_mul (x^2)).add hc) (fun y _ => by
      change 2*x*M*|f y| ≤ x^2 * (f y)^2 + M^2
      have h := sq_nonneg (x*|f y| - M)
      nlinarith [congrArg (fun u => x^2 * u) (sq_abs (f y))])
  rw [intervalIntegral.integral_add (hs.const_mul (x^2)) hc,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  change 2*x*M*M ≤ x^2 * (∫ y in (0:ℝ)..x, (f y)^2) + x*M^2 at hm
  change M^2 ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem scale_moment (hL : 0 ≤ L) :
    (∫ x in (0:ℝ)..L, x * Real.exp (-(1/8)*x)) ≤ 64 := by
  have hd (x : ℝ) : HasDerivAt (fun t => -8 * (t+8) * Real.exp (-(1/8)*t))
      (x * Real.exp (-(1/8)*x)) x := by
    apply ((((hasDerivAt_id' x).add_const 8).const_mul (-8)).mul
      (((hasDerivAt_id' x).const_mul (-(1/8))).exp)).congr_deriv
    ring
  have hc : Continuous (fun x : ℝ => x * Real.exp (-(1/8)*x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable 0 L), mul_zero, Real.exp_zero]
  linarith [mul_nonneg (show 0 ≤ L+8 by linarith) (Real.exp_pos (-(1/8)*L)).le]

theorem scale_square_interval (hL : 0 ≤ L) (A : ℝ)
    (hf : IntervalIntegrable f volume 0 L)
    (hs : IntervalIntegrable (fun x => (f x)^2) volume 0 L) :
    (∫ x in (0:ℝ)..L, (A * Real.exp (-(1/16)*x) * (∫ y in (0:ℝ)..x, |f y|))^2) ≤
      64 * A^2 * (∫ x in (0:ℝ)..L, (f x)^2) := by
  let M := ∫ x in (0:ℝ)..L, (f x)^2
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _
  have hc := intervalIntegral.continuousOn_primitive_interval' hf.abs left_mem_uIcc
  have he : Continuous (fun x : ℝ => A * Real.exp (-(1/16)*x)) := by fun_prop
  have hi := ((he.continuousOn.mul hc).pow 2).intervalIntegrable (μ := volume)
  have hg : Continuous (fun x : ℝ => x * Real.exp (-(1/8)*x)) := by fun_prop
  refine (intervalIntegral.integral_mono_on hL hi
    ((hg.intervalIntegrable 0 L).const_mul (A^2*M)) ?_).trans ?_
  · intro x hx
    have hsub : uIcc 0 x ⊆ uIcc 0 L := by
      rw [uIcc_of_le hx.1, uIcc_of_le hL]
      exact Icc_subset_Icc_right hx.2
    have hcauchy : (∫ y in (0:ℝ)..x, |f y|)^2 ≤ x*M :=
      (scale_cauchy hx.1 (hf.mono_set hsub) (hs.mono_set hsub)).trans
        (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
          le_rfl hx.1 hx.2 (Filter.Eventually.of_forall fun _ => sq_nonneg _) hs) hx.1)
    change (A * Real.exp (-(1/16)*x) * (∫ y in (0:ℝ)..x, |f y|))^2 ≤
      A^2*M * (x * Real.exp (-(1/8)*x))
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hcauchy (sq_nonneg _)).trans_eq ?_
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show -(1/16)*x + -(1/16)*x = -(1/8)*x by ring]
    ring
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (scale_moment hL)
      (show 0 ≤ A^2*M by positivity)).trans_eq (by unfold M; ring)

theorem scale_square_lp (hL : 0 ≤ L) (A : ℝ)
    (hf : MemLp f 2 (volume.restrict (Icc 0 L))) :
    (∫ x in (0:ℝ)..L, (A * Real.exp (-(1/16)*x) * (∫ y in (0:ℝ)..x, |f y|))^2) ≤
      64 * A^2 * (∫ x in (0:ℝ)..L, (f x)^2) := by
  apply scale_square_interval hL A
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr
      (hf.integrable (by norm_num))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr hf.integrable_sq

theorem scale_square {A : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A) (hf : Continuous f) :
    (∫ x in (0:ℝ)..L, (A * Real.exp (-(1/16)*x) * (∫ y in (0:ℝ)..x, |f y|))^2) ≤
      256 * A^2 * (∫ x in (0:ℝ)..L, (f x)^2) := by
  have hl : 0 ≤ L := zero_le_one.trans hL
  apply (scale_square_interval hl A (hf.intervalIntegrable 0 L)
    ((hf.pow 2).intervalIntegrable 0 L)).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hA 2))
    (intervalIntegral.integral_nonneg hl fun _ _ => sq_nonneg _)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_cauchy
#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_moment
#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_square_interval
#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_square_lp
#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_square
