import SolitonClassification.Transverse.ForcePrimitive

/-! # A constant leading quadratic tensor for the pure averaged pair -/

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

def tensor (s : ℝ) := p.flow.Y s ^ 2 + 6*(γ:ℂ)*p.rootVector s ^ 2
def impulse (s : ℝ) := p.flow.T s - (γ:ℂ)*p.flow.e s
def reaction (s : ℝ) := p.rootRate s + p.flow.Y s/3

theorem tensor_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.tensor (2*p.flow.Y t*p.impulse t+6*γ*p.flow.e t*p.reaction t) t := by
  have u := p.root_ne i
  apply (((p.flow.dY t).pow 2).add (((p.root_d i).pow 2).const_mul (6*(γ:ℂ)))).congr_deriv
  rw [p.root_form i,impulse,reaction]
  field_simp
  ring

def tensorPrim (s : ℝ) :=
  2*p.flow.Y s*p.pathPrim s + 6*(γ:ℂ)*p.flow.e s*p.forcePrim s

def tensorRest (s : ℝ) :=
  2*(p.flow.r s:ℂ)^2*p.flow.T s*p.pathPrim s + 2*p.flow.Y s*p.pathRest s +
    6*(γ:ℂ)*(p.axisRate s*p.forcePrim s + p.flow.e s*p.forceRest s)

theorem tensor_prim_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.tensorPrim ((p.flow.h:ℂ)*p.flow.r t*
      (2*p.flow.Y t*p.impulse t+6*γ*p.flow.e t*p.reaction t)+p.tensorRest t/(p.flow.r t:ℂ)^2) t := by
  have u := p.root_ne i
  apply ((((p.flow.dY t).const_mul 2).mul (p.path_prim_d i)).add
    (((p.axis_d i).const_mul (6*(γ:ℂ))).mul (p.force_prim_d i))).congr_deriv
  unfold tensorRest impulse reaction
  field_simp
  ring

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.tensor_prim_d
