import LengthGrowth.ActualFlow.ScaleLength

/-! Stability of the endpoint Volterra equation. The total variation of
the difference bounds every time slice. This removes the need for a
supremum or a time regularity assumption. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

variable {b c p q M N : ℝ → ℝ}

theorem end_primitive_dist (hp : Integrable p half) (hq : Integrable q half)
    (he : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), p s)
    (hf : ∀ t : ℝ, c t = ∫ s in (0:ℝ)..(max t 0), q s) (t : ℝ) :
    |b t - c t| ≤ ∫ s, |p s - q s| ∂half := by
  have hs : Ioc (0:ℝ) (max t 0) ⊆ Ioi 0 := fun _ hx => hx.1
  have hr : half.restrict (Ioc (0:ℝ) (max t 0)) = volume.restrict (Ioc 0 (max t 0)) :=
    Measure.restrict_restrict_of_subset hs
  rw [he t, hf t, intervalIntegral.integral_of_le (le_max_right _ _),
    intervalIntegral.integral_of_le (le_max_right _ _), ← hr,
    ← integral_sub hp.integrableOn hq.integrableOn]
  exact abs_integral_le_integral_abs.trans (setIntegral_le_integral (hp.sub hq).abs
    (Eventually.of_forall fun _ => abs_nonneg _))

private theorem bound_by_constant (hp : Integrable p half) (hq : Integrable q half)
    (hm : Integrable M half) (hn : Integrable N half)
    (hs : (∫ t, N t ∂half) ≤ 1/2)
    (hd : ∀ᵐ t ∂half, |p t - q t| ≤ M t + N t * |b t-c t|)
    (hN : 0 ≤ᵐ[half] N) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ t, |b t - c t| ≤ A) :
    (∫ t, |p t - q t| ∂half) ≤ (∫ t, M t ∂half) + A / 2 := by
  have h : ∀ᵐ t ∂half, |p t - q t| ≤ M t + N t * A := by
    filter_upwards [hd, hN] with t ht hnt
    exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha t) hnt))
  refine (integral_mono_ae (hp.sub hq).abs (hm.add (hn.mul_const A)) h).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hm (hn.mul_const A), integral_mul_const]
  linarith only [mul_le_mul_of_nonneg_right hs hA]

/-- Control of the entire derivative difference, without a priori size
bounds on either primitive and for an arbitrary signed forcing bound. -/
theorem end_variation (hp : Integrable p half) (hq : Integrable q half)
    (hm : Integrable M half) (hn : Integrable N half)
    (hs : (∫ t, N t ∂half) ≤ 1/2)
    (hd : ∀ᵐ t ∂half, |p t - q t| ≤ M t + N t * |b t-c t|)
    (hN : 0 ≤ᵐ[half] N)
    (he : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), p s)
    (hf : ∀ t : ℝ, c t = ∫ s in (0:ℝ)..(max t 0), q s) :
    (∫ t, |p t - q t| ∂half) ≤ 2 * ∫ t, M t ∂half := by
  have hh := bound_by_constant hp hq hm hn hs hd hN
    (integral_nonneg fun _ => abs_nonneg _) (end_primitive_dist hp hq he hf)
  linarith only [hh]

/-- If both lengths stay in the prescribed ball, the feedback
contribution to total variation is also bounded by one half. -/
theorem end_variation_capped (hb : ∀ t, |b t| ≤ 1/2) (hc : ∀ t, |c t| ≤ 1/2)
    (hp : Integrable p half) (hq : Integrable q half)
    (hm : Integrable M half) (hn : Integrable N half)
    (hs : (∫ t, N t ∂half) ≤ 1/2)
    (hd : ∀ᵐ t ∂half, |p t - q t| ≤ M t + N t * |b t-c t|)
    (hM : 0 ≤ᵐ[half] M) (hN : 0 ≤ᵐ[half] N)
    (he : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), p s)
    (hf : ∀ t : ℝ, c t = ∫ s in (0:ℝ)..(max t 0), q s) :
    (∫ t, |p t - q t| ∂half) ≤ (∫ t, M t ∂half) + min (1/2) (∫ t, M t ∂half) := by
  set B := ∫ t, M t ∂half
  have hB : 0 ≤ B := integral_nonneg_of_ae hM
  have hv := end_variation hp hq hm hn hs hd hN he hf
  have ha (t : ℝ) : |b t - c t| ≤ 2 * min (1/2) B := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min ((abs_sub _ _).trans (by linarith [hb t, hc t]))
      ((end_primitive_dist hp hq he hf t).trans hv)
  exact (bound_by_constant hp hq hm hn hs hd hN (by positivity) ha).trans_eq (by ring)

theorem end_stability (hb : ∀ t, |b t| ≤ 1/2) (hc : ∀ t, |c t| ≤ 1/2)
    (hp : Integrable p half) (hq : Integrable q half)
    (hm : Integrable M half) (hn : Integrable N half)
    (hs : (∫ t, N t ∂half) ≤ 1/2)
    (hd : ∀ᵐ t ∂half, |p t - q t| ≤ M t + N t * |b t-c t|)
    (hM : 0 ≤ᵐ[half] M) (hN : 0 ≤ᵐ[half] N)
    (he : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), p s)
    (hf : ∀ t : ℝ, c t = ∫ s in (0:ℝ)..(max t 0), q s) :
    ∀ t : ℝ, |b t - c t| ≤ 2 * ∫ t, M t ∂half := by
  intro t
  have hv := end_variation_capped hb hc hp hq hm hn hs hd hM hN he hf
  exact (end_primitive_dist hp hq he hf t).trans (hv.trans (by
    rw [two_mul]; exact add_le_add le_rfl (min_le_right _ _)))

#print axioms end_primitive_dist
#print axioms end_variation
#print axioms end_variation_capped
#print axioms end_stability

end LengthGrowth.RotatingFront.Rows.Join
