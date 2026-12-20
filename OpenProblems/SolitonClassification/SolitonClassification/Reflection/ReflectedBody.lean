import SolitonClassification.Reflection.ReversedSampling

/-! # No derivative jump in either moving-frame coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Hits
variable {j : ℕ} {z : ℝ → State} {t H s : ℝ} (h : Hits t H j z)

include h

theorem x_d (s : ℝ) : HasDerivAt (reflected z j).x
    (moving z j H s*((reflected z j).sample X₁ s+0)) s := by
  let D (u : ℝ) := moving z j H u*((reflected z j).sample X₁ u+0)
  have r : Function.Periodic D 2 := by
    intro x
    dsimp only [D];rw [h.moving_p x,h.repeating X₁ x]
  refine Glue.propagate h.x_match r (Glue.reflect_derivative h.x_match ?_ ?_) s
  · intro x b
    dsimp only [D];rw [h.moving_eq b,h.sample_eq _ b,add_zero]
    exact (h.step b).fst.fst
  intro x b
  dsimp only [D];rw [h.moving_even _ b,h.negative _ b,rev_X,h.sample_eq _ b,neg_neg,one_mul]
  rfl

theorem y_d (s : ℝ) : HasDerivAt (reflected z j).y
    (moving z j H s*((reflected z j).sample X₂ s+0)) s := by
  let D (u : ℝ) := moving z j H u*((reflected z j).sample X₂ u+0)
  have r : Function.Periodic D 2 := by
    intro x
    dsimp only [D];rw [h.moving_p x,h.repeating X₂ x]
  refine Glue.propagate (y_match z j) r (Glue.reflect_derivative (y_match z j) ?_ ?_) s
  · intro x b
    dsimp only [D];rw [h.moving_eq b,h.sample_eq _ b,add_zero]
    exact (h.step b).fst.snd
  intro x b
  dsimp only [D];rw [h.moving_even _ b,h.negative _ b,rev_Y,at_neg,h.sample_eq _ b,
    add_zero,add_zero,neg_one_mul,mul_neg]
  rfl

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.x_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.y_d
