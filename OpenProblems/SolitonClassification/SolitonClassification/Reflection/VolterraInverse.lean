import SolitonClassification.Reflection.VolterraPowers

/-! # Invertibility without a short time or a small derivative hypothesis -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem Volterra.invertible {A : Path E →L[ℝ] Path E} {M : ℝ}
    (h : Volterra A M) (i : 0≤M) :
    ContinuousLinearMap.IsInvertible (1-A) := by
  apply invert_from_powers
  apply (Real.summable_pow_div_factorial M).of_norm_bounded
  intro n
  apply (A^n).opNorm_le_bound (by positivity)
  intro f
  apply (((A^n) f).norm_le (by positivity)).mpr
  intro p
  exact (h.iterate i f n p).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ p.2.2.1 p.2.2.2))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Sampler.volterra (b : Sampler V E) (T : Path E →L[ℝ] Path V) {M : ℝ}
    (h : ∀ (z : Path E) (p : Domain), ‖T z p‖≤M*‖z p‖) :
    Volterra (b.integral.comp T) M := by
  intro f p
  rw [ContinuousLinearMap.comp_apply,integral_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le p.2.2.1
    (Eventually.of_forall fun t _ => (b.bound _ _ _).trans (h f (p.1,clip t)))
    ((continuous_const.mul (slice_c f p.1).norm).intervalIntegrable _ _)

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Volterra.invertible
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.volterra
