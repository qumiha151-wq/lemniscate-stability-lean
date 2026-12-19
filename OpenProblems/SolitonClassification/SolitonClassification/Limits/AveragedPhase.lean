import SolitonClassification.Limits.MovingPrimitive
import SolitonClassification.Limits.ReturnEquivalence

/-! # An exact averaged equation with a smooth small remainder -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def corrected (r : ℝ) (f : ℝ → State) (x : ℝ) :=
  f x-(2*eps r) • primitive (packed r x (f x))

namespace Trajectory
variable {r : ℝ} {f : ℝ → State} (a : Trajectory r f)
include a

theorem corrected_d (x : ℝ) :
    HasDerivAt (corrected r f)
      (mean (f x)+eps r • error (packed r x (f x))) x := by
  apply ((a.derivative x).sub ((a.moving_d x).const_smul (2*eps r))).congr_deriv
  have i : 2*eps r*r=1 := by unfold eps;field_simp [a.positive.ne']
  let q := packed r x (f x)
  have u : waveField r x (f x) =
      field 0 (M (phase r x)) (V (phase r x)) (f x)+
        eps r • gain q • inputField q :=
    scale_split (a.live x) (a.forward x).ne'
  rw [smul_add,smul_smul,i,one_smul,u,error,smul_sub,smul_smul (eps r) (2:ℝ),
    mul_comm (eps r) 2]
  change _ = mean (f x)+(eps r • gain q • inputField q-(2*eps r) • drift q)
  abel

end Trajectory

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Trajectory.corrected_d
