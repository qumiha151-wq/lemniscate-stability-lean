import SolitonClassification.MomentCone

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- A uniform quadratic remainder pins down the derivative everywhere. -/
theorem rate {f g : ℝ → ℝ} {K : ℝ}
    (e : ∀ s t, |f t - f s - (t-s)*g s| ≤ K*(t-s)^2) (s : ℝ) :
    HasDerivAt f (g s) s := by
  have a : Tendsto (fun t => K*|t-s|) (𝓝[≠] s) (𝓝 (K*|s-s|)) :=
    (continuous_const.mul (continuous_id.sub continuous_const).abs).continuousWithinAt
  simp only [sub_self,abs_zero,mul_zero] at a
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ a
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : t-s≠0 := sub_ne_zero.mpr (show t≠s from ht)
  have eq : slope f s t - g s = (f t - f s - (t-s)*g s)/(t-s) := by
    rw [slope_def_field]
    field_simp
  rw [Real.norm_eq_abs,eq,abs_div,div_le_iff₀ (abs_pos.mpr h),mul_assoc,←sq,sq_abs]
  exact e s t

theorem rational_rate {f g : ℝ → ℝ} {K : ℝ} (c : Continuous f) (d : Continuous g)
    (e : ∀ s t : ℚ, |f t-f s-((t:ℝ)-s)*g s| ≤ K*((t:ℝ)-s)^2) (s : ℝ) :
    HasDerivAt f (g s) s := by
  apply rate (K:=K) (g:=g) _ s
  intro x y
  exact Rat.denseRange_cast.induction_on₂
    (p:=fun x y : ℝ => |f y-f x-(y-x)*g x| ≤ K*(y-x)^2)
    (isClosed_le (by fun_prop) (by fun_prop)) e x y

theorem rational_period {f : ℝ → ℝ} (h : Continuous f)
    (p : ∀ s : ℚ, f (s+1:ℚ) = f s) : Function.Periodic f 1 := by
  intro t
  refine Rat.denseRange_cast.induction_on (p:=fun x : ℝ => f (x+1)=f x) t
    (isClosed_eq (by fun_prop) h) ?_
  intro x
  simpa only [Rat.cast_add,Rat.cast_one] using p x

/-- A bound on rational coordinates is sufficient for the exact
continuous extension, with no extra choice of boundary values. -/
theorem extend {f : ℚ → ℝ} {K : ℝ} (pos : 0 ≤ K)
    (h : ∀ x y : ℚ, |f x - f y| ≤ K*|(x:ℝ)-y|) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x : ℚ, g x = f x := by
  have l : LipschitzWith ⟨K,pos⟩ f := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    rw [Real.dist_eq,Rat.dist_eq]
    exact h x y
  have e := Rat.isUniformEmbedding_coe_real.isUniformInducing
  have d := Rat.isDenseEmbedding_coe_real.isDenseInducing
  exact ⟨d.extend f,
    (uniformContinuous_uniformly_extend e Rat.denseRange_cast l.uniformContinuous).continuous,
    fun x => d.extend_eq l.continuous x⟩

theorem same_extension {f g : ℝ → ℝ} (c : Continuous f) (d : Continuous g)
    (e : ∀ s : ℚ, f s = g s) : f = g := by
  funext s
  exact Rat.denseRange_cast.induction_on (p:=fun y : ℝ => f y = g y) s
    (isClosed_eq c d) e

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.rational_rate
#print axioms ClosedSimilarity.ShapeMoments.rational_period
