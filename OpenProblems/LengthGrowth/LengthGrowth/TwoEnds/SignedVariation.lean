import LengthGrowth.TwoEnds.AnchoredPrimitive

/-! # The two center traces in the anchored primitive for either orientation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Quarter
variable {u v : ℝ → ℝ}

theorem boundary_bulk (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (s : ℝ) :
    (∫ r in (0:ℝ)..s, 2 * deriv u r * deriv v r - 2 * u r ^ 3 * v r) =
      2 * (deriv u s * v s - deriv u 0 * v 0) -
        2 * ∫ r in (0:ℝ)..s, (deriv (deriv u) r + u r ^ 3) * v r := by
  have hp : ContDiff ℝ 1 (deriv u) := hu.deriv'
  obtain ⟨dp,cp⟩ := contDiff_one_iff_deriv.mp hp
  obtain ⟨dv,cv⟩ := contDiff_one_iff_deriv.mp hv
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := s)
    (fun r _ => (dp r).hasDerivAt) (fun r _ => (dv r).hasDerivAt)
    (cp.intervalIntegrable _ _) (cv.intervalIntegrable _ _)
  have e : (fun r => 2 * deriv u r * deriv v r - 2 * u r ^ 3 * v r) =
      fun r => 2 * (deriv u r * deriv v r - u r ^ 3 * v r) := by funext; ring
  have g : Continuous (fun r => u r ^ 3 * v r) := (hu.continuous.pow 3).mul hv.continuous
  rw [e,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun x => deriv u x * deriv v x)
    ((hp.continuous.mul cv).intervalIntegrable _ _) (g.intervalIntegrable _ _),h]
  simp_rw [add_mul (deriv (deriv u) _) (_^3)]
  rw [intervalIntegral.integral_add (f := fun x => deriv (deriv u) x * v x) ((cp.mul hv.continuous).intervalIntegrable _ _)
    (g.intervalIntegrable _ _)]
  ring

theorem anchoredG_variation (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (s : ℝ) :
    HasDerivAt (fun t : ℝ => anchoredG (fun r => u r + t * v r) s)
      (anchoredVariation u v s) 0 := by
  have h := bulk_at (hu.of_le (by norm_num)) hv s
  rw [boundary_bulk hu hv] at h
  unfold anchoredG G
  simp_rw [line_deriv (hu.of_le (by norm_num)) hv]
  have p := (affine_at (u s) (v s) 0).neg.mul (affine_at (deriv u s) (deriv v s) 0)
  have q := (affine_at (u 0) (v 0) 0).mul (affine_at (deriv u 0) (deriv v 0) 0)
  apply ((p.add h).add q).congr_deriv
  unfold anchoredVariation variation
  simp only [Pi.neg_apply]
  ring

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.boundary_bulk
#print axioms LengthGrowth.TwoEnds.anchoredG_variation
