import LengthGrowth.ActualFlow.RowsPositive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Lifting scalar space-time tests to differentiable L²-valued tests.
The mean-value estimate for the difference quotients uses only the first
time derivative on a compact rectangle. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

private theorem local_dom {g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    {M : ℝ} (hs : ∀ t x, M ≤ x → g t x = 0) (t : ℝ) :
    ∃ B : ℝ → ℝ, MemLp B 2 half ∧
      ∀ x : ℝ, 0 < x → ∀ s ∈ closedBall t 1, ‖g s x‖ ≤ ‖B x‖ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := M))).bddAbove_image hg.norm.continuousOn
  refine ⟨(Icc 0 M).indicator (fun _ => C),
    memLp_indicator_const _ measurableSet_Icc C
      (Or.inr (isCompact_Icc.measure_lt_top.ne)), ?_⟩
  intro x hx s hs'
  by_cases h : x ∈ Icc 0 M
  · rw [indicator_of_mem h, Real.norm_eq_abs]
    exact le_trans (hC ⟨(s,x), ⟨hs', h⟩, rfl⟩) (le_abs_self C)
  · rw [hs s x (le_of_not_ge fun hx' => h ⟨hx.le, hx'⟩), norm_zero]
    exact norm_nonneg _

private theorem slice_mem {g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    {M : ℝ} (hs : ∀ t x, M ≤ x → g t x = 0) (t : ℝ) :
    MemLp (g t) 2 half := by
  obtain ⟨B, hm, hb⟩ := local_dom hg hs t
  apply hm.of_le (hg.uncurry_left t).aestronglyMeasurable
  filter_upwards [half_pos] with x hx
  exact hb x hx t (mem_closedBall_self zero_le_one)

private theorem test_limit {l : Filter ℝ} [l.IsCountablyGenerated]
    {F : ℝ → H} {G : H} (f : ℝ → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : ∀ s, ⇑(F s) =ᵐ[half] f s) (hg : ⇑G =ᵐ[half] g)
    {B : ℝ → ℝ} (hm : MemLp B 2 half)
    (hb : ∀ᶠ s in l, ∀ᵐ x ∂half, ‖f s x‖ ≤ ‖B x‖)
    (hc : ∀ᵐ x ∂half, ‖g x‖ ≤ ‖B x‖)
    (hp : ∀ x, Tendsto (fun s => f s x) l (𝓝 (g x))) :
    Tendsto F l (𝓝 G) := by
  let D (s x : ℝ) := ‖f s x - g x‖ ^ 2
  have hi : Integrable (fun x => (2 : ℝ)^2 * ‖B x‖ ^ 2) half :=
    ((memLp_two_iff_integrable_sq_norm hm.1).mp hm).const_mul _
  have ha (s : ℝ) : AEStronglyMeasurable (D s) half :=
    ((((Lp.memLp (F s)).1.congr (hf s)).sub ((Lp.memLp G).1.congr hg))).norm.pow 2
  have hlim : Tendsto (fun s => ∫ x, D s x ∂half) l (𝓝 (∫ _x : ℝ, (0 : ℝ) ∂half)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall ha) ?_ hi ?_
    · filter_upwards [hb] with s hs
      filter_upwards [hs, hc] with x h₁ h₂
      dsimp only [D]
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, two_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) 2
    · filter_upwards with x
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((hp x).sub_const (g x)).norm.pow 2
  have eq (s : ℝ) : (∫ x, D s x ∂half) = dist (F s) G ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F s) G, hf s, hg] with x hs h₁ h₂
    rw [real_inner_self_eq_norm_sq, hs, Pi.sub_apply, h₁, h₂]
  simp_rw [eq, integral_zero] at hlim
  exact tendsto_iff_dist_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hlim.sqrt)

private theorem lift_cont {g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    {M : ℝ} (hs : ∀ t x, M ≤ x → g t x = 0)
    {G : ℝ → H} (he : ∀ t, ⇑(G t) =ᵐ[half] g t) :
    Continuous G := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨B, hm, hb⟩ := local_dom hg hs t
  apply test_limit g (g t) he (he t) hm _ _ (fun x => (hg.uncurry_right x).tendsto t)
  · filter_upwards [closedBall_mem_nhds t zero_lt_one] with s hs'
    filter_upwards [half_pos] with x hx
    exact hb x hx s hs'
  · filter_upwards [half_pos] with x hx
    exact hb x hx t (mem_closedBall_self zero_le_one)

private theorem lift_derivative {f g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t)
    {M : ℝ} (hs : ∀ t x, M ≤ x → g t x = 0)
    {F G : ℝ → H} (he : ∀ t, ⇑(F t) =ᵐ[half] f t)
    (he' : ∀ t, ⇑(G t) =ᵐ[half] g t) (t : ℝ) :
    HasDerivAt F (G t) t := by
  obtain ⟨B, hm, hb⟩ := local_dom hg hs t
  let d (s x : ℝ) := slope (fun r => f r x) t s
  have ha (s : ℝ) : ⇑(slope F t s) =ᵐ[half] d s := by
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (F s - F t), Lp.coeFn_sub (F s) (F t),
      he s, he t] with x hx h₀ h₁ h₂
    unfold d
    rw [hx, Pi.smul_apply, h₀, Pi.sub_apply, h₁, h₂, slope_def_module]
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine test_limit d (g t) ha (he' t) hm ?_ ?_ (fun x => (hd t x).tendsto_slope)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds t zero_lt_one),
      self_mem_nhdsWithin] with s hs' hst
    filter_upwards [half_pos] with x hx
    have h := (convex_closedBall t (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hd r x).hasDerivWithinAt) (hb x hx)
      (mem_closedBall_self zero_le_one) hs'
    have hp : 0 < ‖s-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (show s ≠ t from hst))
    unfold d
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_eq_div]
    exact (div_le_iff₀ hp).mpr h
  · filter_upwards [half_pos] with x hx
    exact hb x hx t (mem_closedBall_self zero_le_one)

theorem lift_test {f g : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t)
    {M : ℝ} (hs : ∀ t x, M ≤ x → f t x = 0 ∧ g t x = 0)
    (ht : ∀ t x, M ≤ |t| → f t x = 0) :
    ∃ F : ℝ → H, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      ∀ t, (⇑(F t) =ᵐ[half] f t) ∧ (⇑(deriv F t) =ᵐ[half] g t) := by
  have hf' (t x : ℝ) (h : M ≤ x) := (hs t x h).1
  have hg' (t x : ℝ) (h : M ≤ x) := (hs t x h).2
  let F (t : ℝ) : H := (slice_mem hf hf' t).toLp _
  let G (t : ℝ) : H := (slice_mem hg hg' t).toLp _
  have he (t : ℝ) : ⇑(F t) =ᵐ[half] f t := (slice_mem hf hf' t).coeFn_toLp
  have he' (t : ℝ) : ⇑(G t) =ᵐ[half] g t := (slice_mem hg hg' t).coeFn_toLp
  have hd' := lift_derivative hg hd hg' he he'
  have hder : deriv F = G := funext fun t => (hd' t).deriv
  refine ⟨F, contDiff_one_iff_deriv.mpr ⟨fun t => (hd' t).differentiableAt, ?_⟩,
    ?_, fun t => ⟨he t, ?_⟩⟩
  · rw [hder]
    exact lift_cont hg hg' he'
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -M) (b := M))
    intro t ht'
    apply abs_le.mp
    by_contra! h
    apply ht'
    apply Lp.ext
    filter_upwards [he t, Lp.coeFn_zero ℂ 2 half] with x hx hz
    rw [hx, hz, ht t x h.le]
    rfl
  · rw [hder]
    exact he' t

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.lift_test

