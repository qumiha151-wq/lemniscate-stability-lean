import LengthGrowth.ActualFlow.RowsPositive
import LengthGrowth.ActualFlow.RowsMultiplier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Spatial tail bounds uniform on the image of the unit ball under a
compact operator. No quantitative rate of decay is assumed. -/

noncomputable section
open MeasureTheory Filter Topology Set
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

/-- A strongly vanishing family of contractions converges in operator norm
after precomposition with a compact map. -/
theorem compact_post {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (K : X →L[ℂ] Y) (hk : IsCompactOperator K) (R : ℝ → Y →L[ℂ] Z)
    (hn : ∀ a, ‖R a‖ ≤ 1) (hl : ∀ y, Tendsto (fun a => ‖R a y‖) atTop (𝓝 0)) :
    Tendsto (fun a => ‖(R a).comp K‖) atTop (𝓝 0) := by
  have hc : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := K.toLinearMap) hk 1
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall (fun a => hb.trans_le (norm_nonneg _)), ?_⟩
  intro ε he
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨S, _, hS, cover⟩ := hc.finite_cover_balls hd
  have hsmall : ∀ᶠ a in atTop, ∀ y ∈ S, ‖R a y‖ < ε / 3 :=
    (eventually_all_finite hS).2 fun y _ => (hl y).eventually (gt_mem_nhds hd)
  filter_upwards [hsmall] with a ha
  refine lt_of_le_of_lt ?_ (show ε / 3 + ε / 3 < ε by linarith)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have hx' : K x ∈ closure (K '' Metric.closedBall 0 1) :=
    subset_closure ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.le, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (cover hx')
  change ‖R a (K x)‖ ≤ _
  calc
    _ = ‖R a (K x - y) + R a y‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖R a (K x - y)‖ + ‖R a y‖ := norm_add_le _ _
    _ ≤ ε / 3 + ε / 3 := by
      apply add_le_add _ (ha y hy).le
      apply ((R a).le_of_opNorm_le (hn a) _).trans
      simpa only [one_mul, dist_eq_norm] using (Metric.mem_ball.mp hxy).le

private theorem projection (a : ℝ) :
    ∃ R : H →L[ℂ] H, ‖R‖ ≤ 1 ∧ ∀ f : H, ⇑(R f) =ᵐ[half] (Ioi a).indicator ⇑f := by
  let A := (Ioi a).indicator (fun _ => ContinuousLinearMap.id ℂ ℂ)
  have hc : AEStronglyMeasurable A half :=
    aestronglyMeasurable_const.indicator measurableSet_Ioi
  have hn : ∀ᵐ x ∂half, ‖A x‖ ≤ 1 := by
    filter_upwards with x
    by_cases hx : x ∈ Ioi a <;> simp [A, hx]
  obtain ⟨R, hr, he⟩ := multiplier_ae (p := 2) hc zero_le_one hn
  refine ⟨R, hr, fun f => ?_⟩
  filter_upwards [he f] with x hx
  rw [hx]
  by_cases h : x ∈ Ioi a <;> simp [A, h]

private theorem tail_lim (R : ℝ → H →L[ℂ] H)
    (he : ∀ a (f : H), ⇑(R a f) =ᵐ[half] (Ioi a).indicator ⇑f) (f : H) :
    Tendsto (fun a => ‖R a f‖) atTop (𝓝 0) := by
  let B (x : ℝ) := ‖f x‖ ^ 2
  have hi : Integrable B half :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  have hs (a : ℝ) : ‖R a f‖ ^ 2 = ∫ x, (Ioi a).indicator B x ∂half := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he a f] with x hx
    rw [real_inner_self_eq_norm_sq, hx]
    by_cases h : x ∈ Ioi a <;> simp [B, h]
  have hlim : Tendsto (fun a => ‖R a f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hs]
    have hzero : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂half := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun a => hi.1.indicator measurableSet_Ioi) ?_ hi ?_
    · filter_upwards with a
      filter_upwards with x
      by_cases h : x ∈ Ioi a
      · rw [indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem h, norm_zero]
        exact sq_nonneg _
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop x] with a ha
      exact (indicator_of_notMem (not_lt.mpr ha : x ∉ Ioi a) B).symm
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim.sqrt

private theorem tail_projection (K : D →L[ℂ] H) (hk : IsCompactOperator K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, 1 ≤ a ∧ ∃ R : H →L[ℂ] H, ‖R.comp K‖ ≤ ε ∧
      ∀ f : H, ⇑(R f) =ᵐ[half] (Ioi a).indicator ⇑f := by
  choose R hn hr using projection
  obtain ⟨a, ha, h⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((compact_post K hk R hn (tail_lim R hr)).eventually (gt_mem_nhds he))).exists
  exact ⟨a, ha, R a, le_of_lt h, hr a⟩

theorem compact_tail_norm (K : D →L[ℂ] H) (hk : IsCompactOperator K)
    {ε : ℝ} (he : 0 < ε) : ∃ a : ℝ, 1 ≤ a ∧ ∀ d : D,
    (eLpNorm (⇑(K d)) 2 (half.restrict (Ioi a))).toReal ≤ ε * ‖d‖ := by
  obtain ⟨a, ha, R, hn, hr⟩ := tail_projection K hk he
  refine ⟨a, ha, fun d => ?_⟩
  have h : ‖R (K d)‖ ≤ ε * ‖d‖ := (R.comp K).le_of_opNorm_le hn d
  rwa [Lp.norm_def, eLpNorm_congr_ae (hr (K d)),
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi] at h

theorem compact_tail (K : D →L[ℂ] H) (hk : IsCompactOperator K) {ε : ℝ}
    (he : 0 < ε) : ∃ a : ℝ, 1 ≤ a ∧ ∀ d : D, ∀ f : H,
    (∀ᵐ x ∂half, ‖f x‖ ≤ ‖K d x‖ ∧ (x ≤ a → f x = 0)) → ‖f‖ ≤ ε * ‖d‖ := by
  obtain ⟨a, ha, R, hn, hr⟩ := tail_projection K hk he
  refine ⟨a, ha, fun d f hf => ?_⟩
  refine le_trans ?_ ((R.comp K).le_of_opNorm_le hn d)
  change ‖f‖ ≤ ‖R (K d)‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hr (K d), hf] with x hx h
  rw [hx]
  by_cases h' : x ∈ Ioi a
  · rw [indicator_of_mem h']
    exact h.1
  · rw [h.2 (le_of_not_gt h'), norm_zero]
    exact norm_nonneg _

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.compact_post
#print axioms LengthGrowth.RotatingFront.Rows.Join.compact_tail_norm
#print axioms LengthGrowth.RotatingFront.Rows.Join.compact_tail

