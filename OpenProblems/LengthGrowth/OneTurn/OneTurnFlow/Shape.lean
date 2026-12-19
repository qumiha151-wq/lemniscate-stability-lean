import OneTurnFlow.BendingError

/-! # Convergence whenever the normalized curvature oscillation vanishes -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


variable (c : ForwardImmersion)

/-- The phase is the tangent at the fixed material base point.
The error is measured on the full unit arclength interval. -/
def RoundLimit : Prop :=
  Tendsto (fun t => ‖(profile c t).arclengthCentroid‖ / c.length t) atTop (𝓝 0) ∧
  TendstoUniformlyOn (fun t => deviation (profile c t) (turn c)) (fun _ => 0)
    atTop (Icc 0 1) ∧
  TendstoUniformlyOn (fun t => deriv (deviation (profile c t) (turn c))) (fun _ => 0)
    atTop (Icc 0 1) ∧
  Tendsto (fun t => bendingError (profile c t) (turn c)) atTop (𝓝 0)

theorem winding_floor (lim : Tendsto c.multicoverOscillation atTop (𝓝 0)) :
    6 ≤ c.initialAbsoluteTurning := by
  have h := lim.add_const (c.initialAbsoluteTurning^2)
  rw [zero_add] at h
  have q : 36 ≤ c.initialAbsoluteTurning^2 := by
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [multicoverOscillation,sub_add_cancel,normalizedProduct]
    nlinarith [c.sharp_energy_length ht,Real.pi_gt_three]
  exact le_of_sq_le_sq (by linarith only [q]) (abs_nonneg _)

theorem length_growth (hf : c.IsNormalFEF) (lim : Tendsto c.multicoverOscillation atTop (𝓝 0)) :
    Tendsto c.length atTop atTop := by
  have f := winding_floor c lim
  have a : 0 < c.initialAbsoluteTurning := by linarith only [f]
  have h := ratio c _ a.le (c.sharp_length_of_oscillation_limit hf f lim)
  have w := h.pos_mul_atTop (by positivity) (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4))
  refine w.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne'

theorem round_of_excess (hf : c.IsNormalFEF) (lim : Tendsto c.multicoverOscillation atTop (𝓝 0)) :
    RoundLimit c := by
  have a := centroid c hf lim (length_growth c hf lim)
  have sn : turn c≠0 := by
    have b : 6 ≤ |turn c| := winding_floor c lim
    exact abs_pos.mp (by linarith only [b])
  have z := lim.sqrt
  rw [sqrt_zero] at z
  refine ⟨a,Metric.tendstoUniformlyOn_iff.mpr ?_,Metric.tendstoUniformlyOn_iff.mpr ?_,?_⟩
  · have m := a.add ((z.const_mul 2).div_const |turn c|)
    rw [mul_zero,zero_div,zero_add] at m
    intro ε ep
    filter_upwards [eventually_ge_atTop 0,m.eventually_lt_const ep] with t ht h
    intro x hx
    rw [dist_zero_left]
    have j := position_error (profile c t) (profile_turn c hf ht) sn hx
    rw [profile_period c ht,profile_excess c ht] at j
    exact j.trans_lt h
  · intro ε ep
    filter_upwards [eventually_ge_atTop 0,z.eventually_lt_const ep] with t ht h
    intro x hx
    rw [dist_zero_left,deviation_d _ sn]
    have j := tangent_error (profile c t) (profile_turn c hf ht) hx
    rw [profile_excess c ht] at j
    exact j.trans_lt h
  · have m := lim.const_mul (2+2*turn c^2)
    rw [mul_zero] at m
    refine squeeze_zero' (Eventually.of_forall (fun t =>
      intervalIntegral.integral_nonneg_of_forall zero_le_one (fun x => sq_nonneg _))) ?_ m
    filter_upwards [eventually_ge_atTop 0] with t ht
    have w := bendingError_le (profile c t) (profile_turn c hf ht) sn
    rw [profile_excess c ht] at w
    exact w

theorem low_energy_shape (hf : c.IsNormalFEF) (nonzero : turn c≠0)
    {s : ℝ} (hs : 0 ≤ s) (cap : 2*c.normalizedProduct s ≤ 16*π^2) :
    RoundLimit c := by
  have h := (sharp c hf nonzero hs cap).2.2.2.1.sub_const (c.initialAbsoluteTurning^2)
  rw [sub_self] at h
  exact round_of_excess c hf h

end OneTurnFlow

#print axioms OneTurnFlow.low_energy_shape
#print axioms OneTurnFlow.round_of_excess
