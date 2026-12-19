import SolitonClassification.Limits.ArcBending

/-! # A parabolic lower envelope shared by all limiting ellipses and diameters -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem across {s t : ℝ} (h : 0<‖W s‖) (j : t∈spanAt W s) :
    ‖Y t-Y s‖≤γ*|t-s| := by
  rw [←Real.norm_eq_abs]
  exact (span_convex W s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=deriv Y) (fun _ v => (a.velocity (active v)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun _ v => (a.speed (active v)).le) (start h) j

theorem projection_bound (h : t∈spanAt W 0) :
    inner ℝ (Y t) (Y 0) ≤ ‖Y 0‖^2 := by
  rw [(a.formula a.peak_pos h).1,inner_add_left,mul_comm (Y 0),mul_comm (companion W 0),
    ←Complex.real_smul,←Complex.real_smul,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,a.orthogonal,mul_zero,add_zero]
  exact mul_le_of_le_one_left (sq_nonneg _) (cos_le_one _)

theorem envelope_active (h : t∈spanAt W 0) : 1-(omega0*t)^2≤‖W t‖ := by
  have b := a.across a.peak_pos h
  rw [sub_zero] at b
  have l := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [norm_sub_sq_real,mul_pow,sq_abs] at l
  have g := a.energy a.peak_pos h
  rw [total,total,a.peak] at g
  have q : 3*γ*(omega0*t)^2=γ^2*t^2 := by rw [←freq];ring
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<3) γ_pos)
  linarith [a.projection_bound h]

theorem envelope (t : ℝ) : 1-(omega0*t)^2≤‖W t‖ := by
  rcases a.classify with h|j
  · have k := a.whole a.peak_pos (a.central_area (norm_pos_iff.mp h.1))
    exact a.envelope_active (k.symm ▸ mem_univ t)
  by_cases i : t∈spanAt W 0
  · exact a.envelope_active i
  rw [j.2.2.1,mem_Ioo] at i
  have w := omega0_pos
  have r : 1 ≤ (omega0*t)^2 := by
    by_cases m : -(1/omega0)<t
    · have o := (div_le_iff₀ w).mp (le_of_not_gt (fun l => i ⟨m,l⟩))
      nlinarith
    have o := (le_div_iff₀ w).mp (show t≤ -1/omega0 by rw [neg_div];exact le_of_not_gt m)
    nlinarith
  exact (sub_nonpos.mpr r).trans (norm_nonneg _)

end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.envelope
