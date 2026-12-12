import LengthGrowth.ActualFlow.JoinStrong

/-! Two continuous real-linear observations of the initial spatial trace.
Only its zeroth component is used. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

private theorem bridge {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (f : ℝ → ℝ) :
    (∫ x, (Ioc 0 ℓ).indicator f x ∂half) = ∫ x in (0:ℝ)..ℓ, f x := by
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hℓ,
    show half = volume.restrict (Ioi (0:ℝ)) from rfl, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc 0 ℓ ⊆ Ioi 0 from fun _ h => h.1)]

private theorem const_norm {ℓ M : ℝ} (hℓ : 0 ≤ ℓ) (hM : 0 ≤ M) (e : H)
    (he : ⇑e =ᵐ[half] (Ioc 0 ℓ).indicator (fun _ => (M : ℂ))) :
    ‖e‖ = M * Real.sqrt ℓ := by
  have hs : ‖e‖ ^ 2 = (M * Real.sqrt ℓ)^2 := by
    calc
      _ = ∫ x, (Ioc 0 ℓ).indicator (fun _ => M^2) x ∂half := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [he] with x hx
        rw [real_inner_self_eq_norm_sq, hx]
        by_cases h : x ∈ Ioc 0 ℓ <;> simp [h, Complex.norm_real, Real.norm_eq_abs]
      _ = _ := by
        rw [bridge hℓ, intervalIntegral.integral_const, smul_eq_mul, mul_pow, Real.sq_sqrt hℓ]
        ring
  exact (sq_eq_sq₀ (norm_nonneg e) (mul_nonneg hM (Real.sqrt_nonneg _))).mp hs

private theorem weight_vector {ℓ M : ℝ} (hℓ : 0 ≤ ℓ) (c : ℝ → ℝ) (hc : Continuous c)
    (hM : 0 ≤ M) (hb : ∀ x ∈ Icc 0 ℓ, |c x| ≤ M) :
    ∃ e : H, ‖e‖ ≤ M * Real.sqrt ℓ ∧
      ∀ u : H, inner ℝ e u = ∫ x in (0:ℝ)..ℓ, c x * (u x).re := by
  have hm : half (Ioc 0 ℓ) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top).ne
  have he := memLp_indicator_const (μ := half) 2 measurableSet_Ioc (M : ℂ) (Or.inr hm)
  let f := (Ioc 0 ℓ).indicator (fun x => (c x : ℂ))
  have hdom (x : ℝ) : ‖f x‖ ≤ ‖(Ioc 0 ℓ).indicator (fun _ => (M : ℂ)) x‖ := by
    by_cases h : x ∈ Ioc 0 ℓ
    · simpa only [f, indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
        using hb x (Ioc_subset_Icc_self h)
    · simp [f, h]
  have hf : MemLp f 2 half :=
    he.of_le ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.indicator
      measurableSet_Ioc) (Filter.Eventually.of_forall hdom)
  refine ⟨hf.toLp _, ?_, fun u => ?_⟩
  · rw [← const_norm hℓ hM (he.toLp _) he.coeFn_toLp]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf.coeFn_toLp, he.coeFn_toLp] with x hx hy
    rw [hx, hy]
    exact hdom x
  · rw [L2.inner_def, ← bridge hℓ]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x ∈ Ioc 0 ℓ
    · simp only [f, indicator_of_mem h]
      change (u x * (starRingEnd ℂ) (c x : ℂ)).re = _
      simp [Complex.mul_re, mul_comm]
    · simp [f, h]

theorem gate_observe {ℓ M : ℝ} (hℓ : 1 ≤ ℓ) (c : ℝ → ℝ) (hc : Continuous c)
    (hM : 0 ≤ M) (hb : ∀ x ∈ Icc 0 ℓ, |c x| ≤ M) :
    ∃ B : (Fin 3 → H) →L[ℝ] (ℝ × ℝ), ‖B‖ ≤ (1+M) * Real.sqrt ℓ ∧
      ∀ u : Fin 3 → H, B u = ((∫ x in (0:ℝ)..ℓ, (u 0 x).re),
        (∫ x in (0:ℝ)..ℓ, c x * (u 0 x).re)) := by
  obtain ⟨e, hn, he⟩ := weight_vector (zero_le_one.trans hℓ) (fun _ => 1) continuous_const
    zero_le_one (fun x _ => by simp)
  obtain ⟨f, hm, hf⟩ := weight_vector (zero_le_one.trans hℓ) c hc hM hb
  let P : (Fin 3 → H) →L[ℝ] H := ContinuousLinearMap.proj 0
  let B := ((innerSL ℝ e).prod (innerSL ℝ f)).comp P
  refine ⟨B, B.opNorm_le_bound (by positivity) ?_, fun u => ?_⟩
  · intro u
    change ‖(inner ℝ e (u 0), inner ℝ f (u 0))‖ ≤ _
    rw [Prod.norm_def]
    have h₁ : ‖e‖ ≤ (1 + M) * Real.sqrt ℓ :=
      hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) (Real.sqrt_nonneg _))
    have h₂ : ‖f‖ ≤ (1 + M) * Real.sqrt ℓ :=
      hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _))
    exact max_le
      ((norm_inner_le_norm _ _).trans (mul_le_mul h₁ (norm_le_pi_norm u 0) (norm_nonneg _)
        (by positivity)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul h₂ (norm_le_pi_norm u 0) (norm_nonneg _)
        (by positivity)))
  · change (inner ℝ e (u 0), inner ℝ f (u 0)) = _
    simp only [he, hf, one_mul]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.gate_observe

