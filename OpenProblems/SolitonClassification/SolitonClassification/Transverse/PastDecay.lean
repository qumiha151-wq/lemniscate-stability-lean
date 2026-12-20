import SolitonClassification.Transverse.TipConvergence

/-! # The frozen section approaches the positive straight direction exponentially -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open GlobalSupport FrozenStress

namespace LaunchData

variable {q : ℝ} {a : Phase} (d : LaunchData q a)

theorem growth {s : ℝ} (h : s ≤ 0) :
    total d.orbit s/4 ≤
      d.orbit.v s+(-d.orbit.k s^3/2+d.orbit.f s)+d.orbit.k s*d.orbit.g s := by
  obtain ⟨k,v,f⟩ := d.signs h
  have j := (le_abs_self _).trans (d.small h).1
  have a : d.orbit.k s^2 ≤ 1/2 := (pow_le_pow_left₀ k.le j 2).trans (by norm_num)
  unfold total
  linarith only [v,f,mul_le_mul_of_nonneg_left (d.small h).2.2.2 k.le,
    mul_le_mul_of_nonneg_left a k.le]

theorem decay {t : ℝ} (i : t ≤ 0) : total d.orbit t ≤ q * exp (t/4) := by
  have w := rises (f:= fun s => total d.orbit s * exp (-(s/4))) i (by
    intro s j
    refine ⟨_,(total_d d.orbit s).mul (((hasDerivAt_id' s).div_const 4).neg.exp),?_⟩
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right (d.growth j.2) (exp_pos (-(s/4))).le])
  rw [zero_div,neg_zero,exp_zero,mul_one,show total d.orbit 0 = q from d.initial,
    exp_neg,← div_eq_mul_inv] at w
  exact (div_le_iff₀ (exp_pos _)).mp w

theorem past_limits :
    Tendsto d.orbit.k atBot (𝓝 0) ∧ Tendsto d.orbit.v atBot (𝓝 0) ∧
    Tendsto d.orbit.f atBot (𝓝 0) := by
  have b : Tendsto (fun s : ℝ => s/4) atBot atBot := by
    simpa [div_eq_mul_inv] using
      (show Tendsto (fun x : ℝ => x) atBot atBot from tendsto_id).atBot_mul_const (by norm_num : 0 < (4:ℝ)⁻¹)
  have w := (tendsto_exp_atBot.comp b).const_mul q
  simp only [Function.comp_def,mul_zero] at w
  refine ⟨squeeze_zero' ?_ ?_ w,squeeze_zero' ?_ ?_ w,squeeze_zero' ?_ ?_ w⟩ <;>
    filter_upwards [eventually_le_atBot 0] with s i <;>
    have h := d.decay i <;> unfold total at h <;>
    obtain ⟨x,y,z⟩ := d.signs i <;> linarith

end LaunchData

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.LaunchData.past_limits
