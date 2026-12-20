import SolitonClassification.Reflection.FrenetScalars

/-! # Lifted tangent and stress frame for the reflected arc -/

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

def basis (s : ℝ) := spin (p.arc.ψ s)
def offset (s : ℝ) := (p.arc.x s:ℂ)+(p.arc.y s:ℂ)*Complex.I
def tangentLocal (s : ℝ) := (p.u0 s:ℂ)-(p.v0 s:ℂ)*Complex.I
def point (s : ℝ) := (p.amp s:ℂ)*p.offset s*p.basis s
def direction (s : ℝ) := p.tangentLocal s*p.basis s
def heading (s : ℝ) := waveAngle (p.arc.θ s)+p.arc.ψ s
def twist (s : ℝ) := -p.m s*p.u0 s*p.normal s

theorem local_eq (s : ℝ) : p.tangentLocal s=relative (p.arc.θ s) := by
  have e : p.u0 s=M (p.arc.θ s+crest)^2 := by rw [u0,u,at_pow,at_m]
  rw [tangentLocal,e,v0,at_v,relative,Complex.ofReal_pow]

theorem unit (s : ℝ) : p.direction s=spin (p.heading s) := by
  rw [direction,heading,p.local_eq,relative_eq,spin_add];rfl

theorem length_one (s : ℝ) : ‖p.direction s‖=1 := by rw [p.unit,spin_unit]

theorem heading_c : Continuous p.heading :=
  (waveAngle_c.comp p.reg.cθ).add p.reg.cψ

theorem twist_d (s : ℝ) : HasDerivAt p.arc.ψ (p.twist s) s := by
  have e : p.arc.sample B₂ s= -2*(p.u0 s*p.normal s) := rfl
  apply (p.full s).dψ.congr_deriv
  rw [e,twist];ring

theorem basis_d (s : ℝ) :
    HasDerivAt p.basis ((p.twist s:ℂ)*Complex.I*p.basis s) s := by
  apply (((p.twist_d s).ofReal_comp.mul_const Complex.I).cexp).congr_deriv
  rw [basis,spin];ring

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.local_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.basis_d
