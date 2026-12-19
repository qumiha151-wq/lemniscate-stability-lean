import SolitonClassification.Limits.EllipseMoments

/-! # Exact limiting moments as the minor axis vanishes -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem abs_cos_moment (j : ℕ) :
    (∫ x in (0:ℝ)..2*π, |cos x|^j) =
      2*(∫ x in (-(π/2))..π/2, cos x^j) := by
  let f (x : ℝ) := |cos x|^j
  have h : Function.Periodic f π := fun x => by simp only [f,cos_add_pi,abs_neg]
  have i := count_cycles (show Continuous f by unfold f;fun_prop) h 2
  norm_num only [Nat.cast_ofNat] at i
  have b := h.intervalIntegral_add_eq 0 (-(π/2))
  rw [zero_add,show -(π/2)+π=π/2 by ring] at b
  have e : (∫ x in (-(π/2))..π/2, f x)=∫ x in (-(π/2))..π/2, cos x^j := by
    apply intervalIntegral.integral_congr
    intro x m
    rw [uIcc_of_le (by linarith [pi_pos] : -(π/2)≤π/2)] at m
    simp only [f,abs_of_nonneg (cos_nonneg_of_mem_Icc m)]
  rw [b,e] at i
  exact i

theorem flat_first : (∫ x in (0:ℝ)..2*π, |cos x|)=4 := by
  have h := abs_cos_moment 1
  simp only [pow_one,integral_cos,sin_neg,sin_pi_div_two] at h
  linarith

theorem flat_third : (∫ x in (0:ℝ)..2*π, |cos x|^3)=8/3 := by
  rw [abs_cos_moment 3,integral_cos_pow_three,sin_neg,sin_pi_div_two];norm_num

theorem tangent_cubic {s t : ℝ} (e : 0≤s) (i : s≤t) (j : t≤1) :
    t^3-s^3≤3*(t-s) := by
  have k : t^2+t*s+s^2≤3 := by
    nlinarith [mul_le_mul_of_nonneg_left i (e.trans i),mul_le_mul_of_nonneg_right i e]
  linarith [mul_le_mul_of_nonneg_right k (sub_nonneg.mpr i)]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.abs_cos_moment
#print axioms ClosedSimilarity.Limits.flat_first
#print axioms ClosedSimilarity.Limits.flat_third
#print axioms ClosedSimilarity.Limits.tangent_cubic
