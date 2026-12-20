import SolitonClassification.Reflection.StressAmplitude

/-! # Cancellation of the fast phase in the curvature equations -/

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

def curvature (s : ℝ) := p.amp s*p.U0 s
def slope (s : ℝ) := p.amp s^2*p.v0 s
def acceleration (s : ℝ) := -p.amp s*p.normal s-p.curvature s^3/2

theorem v_identity (s : ℝ) : p.u0 s^2+p.v0 s^2=1 := oval_wave _
theorem U_identity (s : ℝ) : p.U0 s^2=2*p.u0 s := U_sq _

theorem U_d (s : ℝ) :
    HasDerivAt p.U0 (p.m s*(p.amp s^2+p.U0 s*p.normal s/2)*p.v0 s) s := by
  rw [←p.phase_speed]
  exact p.arc.from_phase (p.full s) Selected.U_d

theorem v_d (s : ℝ) :
    HasDerivAt p.v0 (p.m s*(p.amp s^2+p.U0 s*p.normal s/2)* -(p.U0 s*p.u0 s)) s := by
  rw [←p.phase_speed]
  exact p.arc.from_phase (p.full s) Selected.v_d

theorem curvature_d (s : ℝ) :
    HasDerivAt p.curvature (p.speed s*p.slope s) s := by
  apply ((p.amp_d s).mul (p.U_d s)).congr_deriv
  rw [slope,speed];ring

theorem slope_d (s : ℝ) :
    HasDerivAt p.slope (p.speed s*p.acceleration s) s := by
  apply (((p.amp_d s).pow 2).mul (p.v_d s)).congr_deriv
  simp only [Pi.pow_apply,speed,acceleration,curvature]
  linear_combination -p.m s*p.amp s^2*p.normal s*p.v_identity s +
    (p.m s*p.amp s^4*p.U0 s/2-p.m s*p.amp s^2*p.normal s*p.u0 s/2)*p.U_identity s

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.curvature_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.slope_d
