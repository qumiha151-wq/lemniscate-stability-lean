import SolitonClassification.Ray.ShotFamily

/-! # Joint continuity including the real lift of the angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
variable {X : Type*} [TopologicalSpace X] {c d s : X → ℝ}
    (a : Continuous c) (b : Continuous d) (e : Continuous s)
include a b e

theorem kC : Continuous (fun x => (family (c x) (d x)).k (s x)) :=
  (continuous_apply 0).comp (flightC a b e)

theorem vC : Continuous (fun x => (family (c x) (d x)).v (s x)) :=
  (continuous_apply 1).comp (flightC a b e)

theorem FC : Continuous (fun x => (family (c x) (d x)).F (s x)) :=
  ((continuous_apply 2).comp (flightC a b e)).neg

theorem GC : Continuous (fun x => (family (c x) (d x)).G (s x)) :=
  (continuous_apply 3).comp (flightC a b e)

theorem angleC : Continuous (fun x => (family (c x) (d x)).θ (s x)) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x t => (family (c x) (d x)).k t)
    (kC (a.comp continuous_fst) (b.comp continuous_fst) continuous_snd) e

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.kC
#print axioms ClosedSimilarity.Limits.Ray.angleC
