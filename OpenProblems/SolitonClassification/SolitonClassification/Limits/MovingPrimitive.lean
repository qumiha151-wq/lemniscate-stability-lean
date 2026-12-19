import SolitonClassification.Limits.SmoothError

/-! # Differentiate the corrector along a genuine phase solution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

namespace Trajectory
variable {r : ℝ} {f : ℝ → State} (a : Trajectory r f)
include a

theorem packed_d (x : ℝ) :
    HasDerivAt (fun t => packed r t (f t))
      (r • (dataDot (phase r x),(0:State))+((0:Data),waveField r x (f x))) x := by
  have u : HasDerivAt (phase r) r x := (hasDerivAt_const_mul r).add_const _
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,add_zero]
  exact ((data_d _ _).scomp _ u).prodMk (a.derivative x)

theorem moving_d (x : ℝ) :
    HasDerivAt (fun t => primitive (packed r t (f t)))
      (r • (field 0 (M (phase r x)) (V (phase r x)) (f x)-mean (f x))+
        drift (packed r x (f x))) x := by
  have d := ((primitive_smooth (q:=packed r x (f x)) (a.live x)).differentiableAt
    (by norm_num)).hasFDerivAt
  apply (HasFDerivAt.comp_hasDerivAt (l:=primitive) x d (a.packed_d x)).congr_deriv
  rw [map_add,map_smul]
  exact congrArg (fun y : State => r • y+drift (packed r x (f x)))
    (frozen_d (a.live x) (eps r) (phase r x))

end Trajectory

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Trajectory.moving_d
