import SolitonClassification.Gap.WaveDegree

/-! # The second-order oscillations have degree at most three -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

namespace Degree

theorem load : Degree 1 L := (term Coefficient.x vW).add (term Coefficient.y u)
theorem radial : Degree 1 W := (wave vW).mul load
theorem bearing : Degree 1 R := (wave u).mul load
theorem angular : Degree 1 B₂ := scale (Coefficient.constant (-2)) bearing
theorem pulse : Degree 1 fast := scale (Coefficient.constant (1/2)) ((wave U).mul load)

theorem halfX : Coefficient 1 (fun x _ => x/2) := by
  simpa only [div_eq_mul_inv] using Coefficient.x.mul (Coefficient.constant (2:ℝ)⁻¹)
theorem halfY : Coefficient 1 (fun _ y => y/2) := by
  simpa only [div_eq_mul_inv] using Coefficient.y.mul (Coefficient.constant (2:ℝ)⁻¹)
theorem twoX : Coefficient 1 (fun x _ => 2*x) := (Coefficient.constant 2).mul Coefficient.x
theorem twoY : Coefficient 1 (fun _ y => 2*y) := (Coefficient.constant 2).mul Coefficient.y

theorem along : Degree 2 X₁ :=
  (((wave u).raise (by decide : 0≤2)).sub (scale Coefficient.y bearing)).add (scale halfX radial)
theorem normal : Degree 2 X₂ :=
  (((wave vW).neg.raise (by decide : 0≤2)).add (scale Coefficient.x bearing)).add (scale halfY radial)

theorem quad (q : Quad) : Degree 2 q.val :=
  ((((wave q.base).raise (by decide : 0≤2)).add (term Coefficient.x.sq q.xx)).add
    (term (Coefficient.x.mul Coefficient.y) q.xy)).add (term Coefficient.y.sq q.yy)

theorem gradX (q : Quad) : Degree 1 q.dx := (term twoX q.xx).add (term Coefficient.y q.xy)
theorem gradY (q : Quad) : Degree 1 q.dy := (term Coefficient.x q.xy).add (term twoY q.yy)

theorem cubic (q : Quad) : Degree 3 (residual q) :=
  (((along.mul (gradX q.correction)).add (normal.mul (gradY q.correction))).add
    (radial.mul (quad q.correction))).add (pulse.mul (quad q).neg)

theorem re : Degree 3 secondRe := (cubic realSource).sub (angular.mul (quad imagSource.correction))
theorem im : Degree 3 secondIm := (cubic imagSource).add (angular.mul (quad realSource.correction))

end Degree

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Degree.re
#print axioms ClosedSimilarity.Limits.Selected.Gap.Degree.im
