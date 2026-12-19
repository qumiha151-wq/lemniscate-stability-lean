import OneTurnFlow.Sublinear

/-! # The rescaled centroid tends to the chosen origin -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


variable (c : ForwardImmersion) {t : ℝ}

/-- The original starting point, with the arclength parameter.
Use the initial curve to extend this definition to negative times. -/
def profile (t : ℝ) := (c.regularPositionAt (le_max_left 0 t)).closedFrenetCurve

theorem profile_eq (ht : 0 ≤ t) :
    profile c t=(c.regularPositionAt ht).closedFrenetCurve := by
  unfold profile
  congr 2
  exact max_eq_right ht

theorem profile_period (ht : 0 ≤ t) : (profile c t).period=c.length t := by
  rw [profile_eq c ht];rfl

theorem profile_excess (ht : 0 ≤ t) :
    excess (profile c t) (turn c)=c.multicoverOscillation t := by
  rw [profile_eq c ht,excess_eq c ht]

theorem profile_turn (hf : c.IsNormalFEF) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..(profile c t).period,(profile c t).curvature s)=turn c := by
  rw [profile_eq c ht,c.nash_closed_turn_at hf ht];rfl

theorem multiplier_limit (lim : Tendsto c.multicoverOscillation atTop (𝓝 0)) :
    Tendsto (fun t => 2*√(c.multicoverOscillation t)*c.normalizedProduct t) atTop (𝓝 0) := by
  have b := lim.add_const (c.initialAbsoluteTurning^2)
  simp only [multicoverOscillation,sub_add_cancel,zero_add] at b
  have h := (lim.sqrt.const_mul 2).mul (b.div_const 2)
  simpa only [sqrt_zero,mul_zero,zero_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using h

theorem mean_limit (hf : c.IsNormalFEF) (l : ℂ →L[ℝ] ℝ) (lc : ∀ z,|l z| ≤ ‖z‖)
    (lim : Tendsto c.multicoverOscillation atTop (𝓝 0)) (ltop : Tendsto c.length atTop atTop) :
    Tendsto (fun t => |l (profile c t).arclengthCentroid| / c.length t) atTop (𝓝 0) := by
  have z : Tendsto (fun t => |meanCoord l c t| / c.length t) atTop (𝓝 0) := by
    apply sublinear (F:=deriv (meanCoord l c)) (g:=fun t => (c.energy t)⁻¹)
      (G:=fun t => c.dissipation t/c.energy t^2) ltop
    · filter_upwards [eventually_ge_atTop 0] with t ht using scale_dominates c ht
    intro ε ep
    filter_upwards [eventually_gt_atTop 0,(multiplier_limit c lim).eventually
      (gt_mem_nhds ep)] with t ht b
    refine ⟨(mean_d l c hf ht).differentiableAt.hasDerivAt,inverse_d c hf ht,
      (drift_bound c l hf lc ht).trans ?_⟩
    exact mul_le_mul_of_nonneg_right b.le (div_nonneg (c.dissipation_nonneg _) (sq_nonneg _))
  refine z.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [profile_eq c ht,mean_eq l c ht]

/-- Any fixed origin works. No time-dependent translation is required. -/
theorem centroid (hf : c.IsNormalFEF) (lim : Tendsto c.multicoverOscillation atTop (𝓝 0))
    (ltop : Tendsto c.length atTop atTop) :
    Tendsto (fun t => ‖(profile c t).arclengthCentroid‖ / c.length t) atTop (𝓝 0) := by
  have q := (mean_limit c hf Complex.reCLM Complex.abs_re_le_norm lim ltop).add
    (mean_limit c hf Complex.imCLM Complex.abs_im_le_norm lim ltop)
  rw [zero_add] at q
  refine squeeze_zero' ?_ ?_ q
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact div_nonneg (norm_nonneg _) (c.length_pos ht).le
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [←add_div]
  exact div_le_div_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _) (c.length_pos ht).le

end OneTurnFlow

#print axioms OneTurnFlow.centroid
