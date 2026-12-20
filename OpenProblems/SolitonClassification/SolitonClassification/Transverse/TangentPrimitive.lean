import SolitonClassification.Transverse.StressVector

/-! # An exact primitive for the fast part of the tangent -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)
variable {t : ℝ}

def tangentPrim (s : ℝ) : ℂ := excess (p.z.phase s)-Complex.I*p.flow.m s
def tangentDrift (s : ℝ) : ℂ := (p.flow.m s:ℂ)^2-γ-Complex.I*p.flow.v s

theorem tangent_prim_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.tangentPrim (p.tangentDrift t*p.flow.clock t) t := by
  have d := ((excess_d _).comp t (p.z.phase_d p.clear i)).ofReal_comp
  apply (d.sub (((p.flow.m_d (p.live i)).ofReal_comp).const_mul Complex.I)).congr_deriv
  rw [tangentDrift,(p.z.exact_oval right_pos p.clear t i).1]
  push_cast
  ring

theorem clock_form (t : ℝ) : (p.flow.clock t:ℂ) =
    p.flow.h*p.flow.r t/2-(p.flow.m t:ℂ)*p.flow.F t/(p.flow.r t:ℂ)^2 := by
  rw [p.radius_sq,Motion.clock]
  push_cast
  rfl

def pathPrim (s : ℝ) := 2*p.flow.e s*p.tangentPrim s
def pathRest (s : ℝ) : ℂ := 2*(p.axisRate s*p.tangentPrim s -
  p.flow.e s*p.tangentDrift s*p.flow.m s*p.flow.F s)

theorem path_prim_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.pathPrim
      ((p.flow.h:ℂ)*p.flow.r t*(p.flow.T t-γ*p.flow.e t)+p.pathRest t/(p.flow.r t:ℂ)^2) t := by
  have u := p.root_ne i
  apply (((p.axis_d i).const_mul 2).mul (p.tangent_prim_d i)).congr_deriv
  have e : p.flow.T t-γ*p.flow.e t = p.flow.e t*p.tangentDrift t := by
    rw [p.tangent_form i,tangentDrift]
    ring
  rw [p.clock_form t,e,pathRest]
  field_simp
  ring

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.path_prim_d
