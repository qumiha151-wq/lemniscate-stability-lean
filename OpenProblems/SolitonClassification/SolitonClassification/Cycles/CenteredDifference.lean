import SolitonClassification.Cycles.CompactTests

/-! # Differentiate a centered second difference in its radius -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def pairDiff (a b c : F) := c-b-(b-a)

def curvature (G : E → F) (z v : E) := fderiv ℝ (fderiv ℝ G) z v v

def centered (G : E → F) (x h : E) (t : ℝ) :=
  pairDiff (G (x-t • h)) (G x) (G (x+t • h))

def centerSlope (G : E → F) (x h : E) (t : ℝ) :=
  (fderiv ℝ G (x+t • h)-fderiv ℝ G (x-t • h)) h

theorem center_d {G : E → F} {x h : E} {t : ℝ}
    (a : DifferentiableAt ℝ G (x+t • h)) (b : DifferentiableAt ℝ G (x-t • h)) :
    HasDerivAt (centered G x h) (centerSlope G x h t) t := by
  have u := a.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id' t).smul_const h).const_add x)
  have v := b.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id' t).smul_const h).const_sub x)
  simpa only [one_smul,map_neg,neg_neg] using! (u.sub_const (G x)).sub (v.const_sub (G x))

theorem curvature_scale (G : E → F) (z v : E) (a : ℝ) :
    curvature G z (a • v) = a^2 • curvature G z v := by
  simp [curvature,pow_two,smul_smul]

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.center_d
