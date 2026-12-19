import SolitonClassification.Limits.AngularMomentum

/-! # Range of the angle and the principal axes at the stress maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem full_angle (k : spanAt W s=univ) :
    StrictMono (angleFrom W s) ∧ Function.Surjective (angleFrom W s) := by
  have m (t : ℝ) : t∈spanAt W s := k.symm ▸ mem_univ t
  have d := fun t => a.angle_d (active (m s)) (m t)
  have i : Differentiable ℝ (angleFrom W s) := fun t => (d t).differentiableAt
  have b (t : ℝ) : omega0≤deriv (angleFrom W s) t := by
    rw [(d t).deriv]
    exact a.rate_bound (active (m t))
  refine ⟨strictMono_of_deriv_pos (fun x => omega0_pos.trans_le (b x)),?_⟩
  intro x
  let r := |x|/omega0
  have p := omega0_pos
  have q : omega0*r=|x| := mul_div_cancel₀ _ p.ne'
  have l : 0≤r := by unfold r;positivity
  have h := mul_sub_le_image_sub_of_le_deriv i b (show s-r≤s by linarith)
  have j := mul_sub_le_image_sub_of_le_deriv i b (show s≤s+r by linarith)
  rw [angle_self] at h j
  apply intermediate_value_univ (s-r) (s+r) i.continuous
  exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩

theorem peak_pos : 0<‖W 0‖ := by rw [a.peak];norm_num

theorem major : ‖companion W 0‖=3*omega0 := by
  rw [companion_norm,radius,a.peak,Real.sqrt_one,mul_one]

theorem upper (t : ℝ) : ‖companion W t‖≤3*omega0 := by
  rw [companion_norm]
  exact mul_le_of_le_one_right (mul_pos (by norm_num) omega0_pos).le
    ((Real.sqrt_le_sqrt (a.cap t)).trans (by norm_num))

theorem orthogonal : inner ℝ (companion W 0) (Y 0)=0 := by
  have h : IsLocalMax (fun t => ‖companion W t‖^2) 0 := by
    refine Eventually.of_forall fun t => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) ((a.upper t).trans_eq a.major.symm) _
  have e := h.hasDerivAt_eq_zero (a.second a.peak_pos).norm_sq
  rw [←Complex.ofReal_neg,←Complex.real_smul,real_inner_smul_right] at e
  have p : 0<angular W 0 := omega0_pos.trans_le (a.rate_bound a.peak_pos)
  exact (mul_eq_zero.mp (mul_eq_zero.mp e |>.resolve_left (by norm_num))).resolve_left
    (neg_ne_zero.mpr p.ne')

end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.full_angle
#print axioms ClosedSimilarity.Limits.Trace.orthogonal
