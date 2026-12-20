import SolitonClassification.Reflection.ImageRates

/-! # The physical stress scales quadratically for either orientation -/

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

namespace Images
open ShapeMoments.Shooting

variable {p q : Profile} {r s : ℝ} {j : Bool}
    (k : ∀ t, q.c.k t=r*(ShapeMoments.Shooting.sign j*p.c.k (s+r*t)))
include k

theorem slope (t : ℝ) :
    q.c.v t=r*(ShapeMoments.Shooting.sign j*(p.c.v (s+r*t)*r)) := by
  have e := q.c.dk t
  rw [funext k] at e
  have h := ((((p.c.dk _).comp t (label_rate s r t)).const_mul
    (ShapeMoments.Shooting.sign j)).const_mul r)
  exact e.unique h

theorem stress (t : ℝ) :
    Radius.stress q.c t=r^2*Radius.stress p.c (s+r*t) := by
  unfold Radius.stress
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),k,slope k]
  cases j <;> simp only [ShapeMoments.Shooting.sign,Bool.false_eq_true,↓reduceIte] <;> ring

theorem scale (u : r≠0) : q.H=r^2*p.H := by
  apply le_antisymm
  · rw [Profile.H,stress k]
    exact mul_le_mul_of_nonneg_left (p.peak _) (sq_nonneg _)
  have y := q.peak ((p.o-s)/r)
  rw [stress k,mul_div_cancel₀ _ u,add_sub_cancel] at y
  exact y

end Images

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Images.stress
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Images.scale
