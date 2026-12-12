import SolitonClassification.FrozenCancellation
import SolitonClassification.FrozenStressTail
import SolitonClassification.FrozenTailSigns
import SolitonClassification.FrozenDrift

/-! Passage from the raw transverse limit to the exponential barrier variable. -/
noncomputable section
open Filter
open scoped Topology
namespace ClosedSimilarity.FrozenStress.Orbit

variable (z : Orbit)

/-- A bounded tangent factor times curvature is negligible on the radial scale. -/
private theorem small_curvature_factor {u : ℝ → ℝ} (hu : ∀ s, |u s| ≤ 1)
    (ha : Tendsto z.amplitude atTop atTop)
    (hr : Tendsto (fun s => z.h s / z.amplitude s) atTop (𝓝 1)) :
    Tendsto (fun s => z.k s * u s / z.h s) atTop (𝓝 0) := by
  have rt : Tendsto z.root atTop atTop := Real.tendsto_sqrt_atTop.comp ha
  have hk : Tendsto (fun s => z.k s * u s / z.amplitude s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2:ℝ))).div_atTop rt)
    filter_upwards [ha.eventually_gt_atTop 0] with s hp
    have rp : 0 < z.root s := Real.sqrt_pos.mpr hp
    have rs : z.root s ^ 2 = z.amplitude s := Real.sq_sqrt hp.le
    have sk : z.k s ^ 2 / 2 ≤ z.amplitude s := by
      nlinarith [z.amplitude_sq s, sq_nonneg (z.v s)]
    have bk : |z.k s| ≤ 2 * z.root s := by
      nlinarith only [sq_abs (z.k s), rs, sk, rp]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hp, ← rs]
    calc
      _ ≤ 2 * z.root s / z.root s ^ 2 :=
        div_le_div_of_nonneg_right
          ((mul_le_of_le_one_right (abs_nonneg _) (hu s)).trans bk) (sq_nonneg _)
      _ = 2 / z.root s := by field_simp [rp.ne']
  have ht := hk.div hr one_ne_zero
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [ha.eventually_gt_atTop 0] with s hp
  exact div_div_div_cancel_right₀ hp.ne' _ _

/-- In the outgoing limit the two rational corrections vanish after
normalization and the exponential weight tends to one. -/
theorem q0_tendsto {C : ℝ} (hi : Tendsto z.rawI atTop (𝓝 C))
    (hh : Tendsto (fun s => -z.radial s) atTop atTop)
    (ha : Tendsto z.amplitude atTop atTop)
    (he : Tendsto z.along atTop (𝓝 (-1))) :
    Tendsto z.q0 atTop (𝓝 (-C)) := by
  change Tendsto z.h atTop atTop at hh
  have hr : Tendsto (fun s => z.h s / z.amplitude s) atTop (𝓝 1) := by
    simpa only [h, along, neg_div, neg_neg] using he.neg
  have hs : Tendsto (fun s => Real.sqrt (z.h s / z.amplitude s)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hr
  have hb : Tendsto (fun s => z.B s / Real.sqrt (z.h s)) atTop (𝓝 C) := by
    have ht := hi.div hs one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [ha.eventually_gt_atTop 0,hh.eventually_gt_atTop 0] with s hp hh'
    rw [Pi.div_apply, Real.sqrt_div hh'.le]
    unfold rawI root across B
    field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr hh').ne']
    rw [Real.sq_sqrt hp.le, mul_comm]
  have hf := z.small_curvature_factor (u := z.f) (fun s => by
    unfold f
    rw [abs_neg]
    nlinarith only [sq_abs (z.p s), z.unit s, sq_nonneg (z.q s)]) ha hr
  have hg := z.small_curvature_factor (u := z.g) (fun s => by
    unfold g
    nlinarith only [sq_abs (z.q s), z.unit s, sq_nonneg (z.p s)]) ha hr
  have hd : Tendsto (fun s => z.D s / z.h s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (4/3:ℝ))).div_atTop hh)
    filter_upwards [hh.eventually_gt_atTop 0] with s hp
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (z.D_bound s) hp.le
  have hrt : Tendsto (fun s => Real.sqrt (z.h s)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hh
  have hl : Tendsto (fun s => z.L s / Real.sqrt (z.h s)) atTop (𝓝 C) := by
    have hc := ((hg.div_const 3).add ((hd.div_atTop hh).div_const 9)).div_atTop hrt
    have ht := hb.add hc
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [hh.eventually_gt_atTop 0] with s hp
    unfold L
    field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne']
    ring
  have hp : Tendsto (fun s => -z.P s / (6 * z.h s ^ 2)) atTop (𝓝 0) := by
    have ht := (((hf.sub (((hb.pow 2).const_mul 3).div_const 2)).neg).div_const 6).div_atTop hh
    apply ht.congr'
    filter_upwards [hh.eventually_gt_atTop 0] with s hs'
    unfold P
    field_simp [hs'.ne', (Real.sqrt_pos.mpr hs').ne']
    rw [Real.sq_sqrt hs'.le]
    ring
  have ht := hl.neg.mul ((Real.continuous_exp.tendsto 0).comp hp)
  simp only [Function.comp_def, Real.exp_zero, mul_one] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun s => by unfold q0 cancelWeight; ring)

end ClosedSimilarity.FrozenStress.Orbit
#print axioms ClosedSimilarity.FrozenStress.Orbit.q0_tendsto
