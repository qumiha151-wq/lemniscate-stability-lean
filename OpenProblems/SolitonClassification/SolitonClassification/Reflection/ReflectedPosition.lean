import SolitonClassification.Reflection.ReflectedFrame

/-! # Cancellation of dilation and rotation in the derivative of position -/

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

namespace Journey
variable (p : Journey)

theorem x_velocity (s : ℝ) : HasDerivAt p.arc.x
    (p.m s*(p.u0 s-p.arc.y s*(p.u0 s*p.normal s)+p.arc.x s/2*(p.v0 s*p.normal s))) s := by
  have v := (p.full s).dx
  rw [add_zero] at v
  exact v

theorem y_velocity (s : ℝ) : HasDerivAt p.arc.y
    (p.m s*(-p.v0 s+p.arc.x s*(p.u0 s*p.normal s)+p.arc.y s/2*(p.v0 s*p.normal s))) s := by
  have v := (p.full s).dy
  rw [add_zero] at v
  exact v

theorem frame_d (s : ℝ) : HasDerivAt (fun u => (p.amp u:ℂ)*p.offset u)
    ((p.speed s:ℂ)*p.tangentLocal s-(p.amp s:ℂ)*p.offset s*(p.twist s:ℂ)*Complex.I) s := by
  have d := (p.x_velocity s).ofReal_comp.add ((p.y_velocity s).ofReal_comp.mul_const Complex.I)
  apply ((p.amp_d s).ofReal_comp.mul d).congr_deriv
  simp only [offset,speed,tangentLocal,twist,Pi.add_apply]
  push_cast
  linear_combination -(p.amp s:ℂ)*p.m s*p.arc.y s*p.u0 s*p.normal s*Complex.I_sq

theorem point_d (s : ℝ) : HasDerivAt p.point ((p.speed s:ℂ)*p.direction s) s := by
  apply ((p.frame_d s).mul (p.basis_d s)).congr_deriv
  rw [direction];ring

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.point_d
