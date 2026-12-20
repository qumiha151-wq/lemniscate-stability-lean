import SolitonClassification.Reflection.ReflectedPosition

/-! # The tangent has the correct curvature and real-valued phase -/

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

def fastTurn (s : ℝ) := p.m s*p.arc.phaseSpeed p.ε s*p.U0 s

theorem local_d (s : ℝ) :
    HasDerivAt p.tangentLocal ((p.fastTurn s:ℂ)*Complex.I*p.tangentLocal s) s := by
  have d : HasDerivAt p.u0 (p.m s*p.arc.phaseSpeed p.ε s*(p.U0 s*p.v0 s)) s :=
    p.arc.from_phase (p.full s) Selected.u_d
  have e := p.v_d s
  rw [←p.phase_speed] at e
  apply (d.ofReal_comp.sub (e.ofReal_comp.mul_const Complex.I)).congr_deriv
  rw [tangentLocal,fastTurn]
  push_cast
  linear_combination (p.m s:ℂ)*p.arc.phaseSpeed p.ε s*p.U0 s*p.v0 s*Complex.I_sq

theorem angular_velocity (s : ℝ) :
    p.fastTurn s+p.twist s=p.speed s*p.curvature s := by
  rw [fastTurn,p.phase_speed,twist,speed,curvature]
  linear_combination p.m s*p.normal s/2*p.U_identity s

theorem direction_d (s : ℝ) :
    HasDerivAt p.direction (((p.speed s*p.curvature s:ℝ):ℂ)*Complex.I*p.direction s) s := by
  apply ((p.local_d s).mul (p.basis_d s)).congr_deriv
  rw [direction,←p.angular_velocity]
  push_cast
  ring

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.direction_d
