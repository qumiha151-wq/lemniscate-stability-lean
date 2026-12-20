import SolitonClassification.Reflection.GlobalReflections

/-! # Stress amplitude and physical arclength speed -/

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

def amp (s : ℝ) := p.R*√(p.arc.w s)
def speed (s : ℝ) := p.m s*p.amp s
def u0 (s : ℝ) := atPhase u (p.arc.θ s)
def v0 (s : ℝ) := atPhase vW (p.arc.θ s)
def U0 (s : ℝ) := atPhase U (p.arc.θ s)
def normal (s : ℝ) := p.arc.x s*p.v0 s+p.arc.y s*p.u0 s

theorem amp_pos (s : ℝ) : 0<p.amp s := mul_pos p.Rp (Real.sqrt_pos.mpr (p.wp _))
theorem speed_pos (s : ℝ) : 0<p.speed s := mul_pos (p.mp _) (p.amp_pos _)
theorem amp_sq (s : ℝ) : p.amp s^2=p.R^2*p.arc.w s := by
  rw [amp,mul_pow,Real.sq_sqrt (p.wp _).le]

theorem amp_c : Continuous p.amp := continuous_const.mul p.reg.cw.sqrt
theorem speed_c : Continuous p.speed := p.m_c.mul p.amp_c
theorem amp_p : Function.Periodic p.amp 2 := by intro s;rw [amp,p.w_p s,amp]
theorem speed_p : Function.Periodic p.speed 2 := p.m_p.mul p.amp_p

theorem amp_d (s : ℝ) : HasDerivAt p.amp (-p.speed s*p.v0 s*p.normal s/2) s := by
  apply ((((p.full s).dw).sqrt (p.wp s).ne').const_mul p.R).congr_deriv
  have w := Real.sqrt_pos.mpr (p.wp s)
  have k : p.arc.sample W s=p.v0 s*p.normal s := rfl
  rw [k,speed,amp]
  field_simp
  rw [Real.sq_sqrt (p.wp s).le]
  ring

theorem phase_speed (s : ℝ) :
    p.arc.phaseSpeed p.ε s=p.amp s^2+p.U0 s*p.normal s/2 := by
  have k : p.arc.sample fast s=1/2*(p.U0 s*p.normal s) := rfl
  rw [Arc.phaseSpeed,k,p.amp_sq,p.scale]
  ring

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.amp_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.phase_speed
