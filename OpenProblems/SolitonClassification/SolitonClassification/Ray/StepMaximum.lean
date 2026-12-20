import SolitonClassification.Ray.LocalFrequency

/-! # Turning variable-length local gains into a global affine lower bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

/-- At the last maximum after subtracting the desired slope, no full step fits.
Only the possible loss over the final partial step has to be paid. -/
theorem step_maximum {f : ℝ → ℝ} {a b M u : ℝ} (p : 0 < M) (o : a ≤ b)
    (cont : ContinuousOn f (Icc a b))
    (loss : ∀ s ∈ Icc a b, f s - M*(b-s) ≤ f b)
    (step : ∀ s ∈ Icc a b, f a ≤ f s →
      ∃ l ∈ Ioc 0 u, s+l ≤ b → f s + 2*M*l ≤ f (s+l)) :
    f a + M*(b-a) - 2*M*u ≤ f b := by
  obtain ⟨s,i,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr o)
    (show ContinuousOn (fun t => f t - M*t) (Icc a b) from cont.sub (by fun_prop))
  have g : f a - M*a ≤ f s - M*s := h (left_mem_Icc.mpr o)
  have v : f a ≤ f s := by linarith only [g,mul_le_mul_of_nonneg_left i.1 p.le]
  obtain ⟨l,j,d⟩ := step s i v
  have m : b < s+l := by
    by_contra! r
    have q : f (s+l) - M*(s+l) ≤ f s - M*s := h
      (show s+l ∈ Icc a b from ⟨by linarith [i.1,j.1],r⟩)
    linarith only [q,d r,mul_pos p j.1]
  have w : b-s ≤ u := by linarith [j.2]
  linarith only [loss s i,g,mul_le_mul_of_nonneg_left w p.le]

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.step_maximum
