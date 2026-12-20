import SolitonClassification.Ray.AreaConstant

/-! # The averaged stress derivative has no transverse component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem zero_parallel {Y W : ℝ → ℂ} {t : ℝ} (p : 0 < ‖W t‖) (d : area Y W t = 0) :
    Y t * conj (W t) = W t * conj (Y t) ∧ axis W t^2*conj (Y t) = Y t := by
  have q := Complex.ofReal_ne_zero.mpr (show 3*omega0*radius W t ≠ 0 by
    have := omega0_pos
    have := radius_pos p
    positivity)
  rw [area,axis_formula p,map_mul,Complex.conj_ofReal] at d
  have a : Y t*conj (axis W t) = axis W t*conj (Y t) := by
    apply mul_left_cancel₀ q
    linear_combination d
  have g := Complex.mul_conj (axis W t)
  rw [Complex.normSq_eq_norm_sq,axis_unit p] at g
  simp only [one_pow,Complex.ofReal_one] at g
  constructor
  · rw [axis,map_div₀,Complex.conj_ofReal] at a
    have y := Complex.ofReal_ne_zero.mpr p.ne'
    field_simp at a
    exact a
  · linear_combination -(axis W t)*a + Y t*g

theorem fixed_axis {W : ℝ → ℂ} {V : ℂ} {t : ℝ} (p : 0 < ‖W t‖)
    (v : HasDerivAt W V t) (k : V*conj (W t) = W t*conj V) :
    HasDerivAt (axis W) 0 t := by
  have w := v.norm_sq.sqrt (sq_pos_of_pos p).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at w
  apply (v.div w.ofReal_comp (Complex.ofReal_ne_zero.mpr p.ne')).congr_deriv
  have u := Complex.ofReal_ne_zero.mpr p.ne'
  have h := Complex.mul_conj (W t)
  rw [Complex.normSq_eq_norm_sq,Complex.ofReal_pow] at h
  push_cast
  rw [polar]
  field_simp
  linear_combination W t*k - 2*V*h

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.zero_parallel
#print axioms ClosedSimilarity.Limits.Ray.fixed_axis
