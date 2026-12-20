import SolitonClassification.Transverse.AreaPrimitive

/-! # The corrected tensor and area have only inverse powers of the stress scale in their derivatives -/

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

def tensorC (s : ℝ) := (p.flow.h:ℂ)*p.tensor s-p.tensorPrim s/(p.flow.r s:ℂ)
def crossC (s : ℝ) := p.flow.h*p.cross s-(p.crossPrim s).im/p.flow.r s^2

def tensorDefect (s : ℝ) :=
  p.tensorPrim s*p.flow.v s*p.flow.F s-p.tensorRest s
def crossDefect (s : ℝ) : ℝ :=
  2*(p.crossPrim s).im*p.flow.v s*p.flow.F s-(p.crossRest s).im

theorem tensorC_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.tensorC (p.tensorDefect t/(p.flow.r t:ℂ)^3) t := by
  have u := p.root_ne i
  apply (((p.tensor_d i).const_mul (p.flow.h:ℂ)).sub
    ((p.tensor_prim_d i).div (p.flow.r_d (p.live i)).ofReal_comp u)).congr_deriv
  rw [tensorDefect]
  push_cast
  field_simp
  ring

theorem crossC_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.crossC (p.crossDefect t/p.flow.r t^4) t := by
  have u := p.flow.r_pos (p.live i)
  apply (((p.cross_d i).const_mul p.flow.h).sub
    ((p.im_prim_d i).div ((p.flow.r_d (p.live i)).pow 2) (pow_ne_zero 2 u.ne'))).congr_deriv
  simp only [crossDefect,Pi.pow_apply]
  field_simp
  ring

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.tensorC_d
#print axioms ClosedSimilarity.Limits.Ray.Trip.crossC_d
