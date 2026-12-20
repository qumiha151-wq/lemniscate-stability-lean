import SolitonClassification.Transverse.TangentPrimitive

/-! # The remaining vector oscillation is a derivative of a cubic support expression -/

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

def loadPair (s : ℝ) : ℂ := p.flow.F s-2*Complex.I*p.support s
def loadSpin (s : ℝ) : ℂ := p.support s+2*Complex.I*p.flow.F s

theorem load_pair_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.loadPair ((p.flow.h:ℂ)*p.flow.r t*p.flow.m t*p.loadSpin t-2*Complex.I) t := by
  apply ((p.load_d t).ofReal_comp.sub ((p.support_d t).ofReal_comp.const_mul
    (2*Complex.I))).congr_deriv
  have d : p.flow.K t = p.flow.r t*p.flow.m t :=
    (mul_div_cancel₀ _ (p.flow.r_pos (p.live i)).ne').symm
  rw [loadSpin,d]
  push_cast
  ring

theorem average_root (i : t ∈ Icc 0 rightTime) :
    p.rootRate t+p.flow.Y t/3 =
      (p.flow.e t*((p.flow.v t:ℂ)/2*p.loadPair t+(p.flow.m t:ℂ)^2*p.loadSpin t))/3 := by
  rw [rootRate,p.frameY,p.tangent_form i,loadPair,loadSpin]
  linear_combination -(p.flow.F t:ℂ)*p.flow.e t*p.flow.v t*Complex.I_sq * (2/3)

def forcePrim (s : ℝ) := p.flow.m s*p.flow.e s*p.loadPair s/3

def forceRest (s : ℝ) : ℂ :=
  ((p.flow.m s:ℂ)*p.axisRate s*p.loadPair s -
   p.flow.v s*p.flow.m s*(p.flow.F s:ℂ)*p.flow.e s*p.loadPair s -
   2*Complex.I*(p.flow.r s:ℂ)^2*p.flow.m s*p.flow.e s)/3

theorem force_prim_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.forcePrim ((p.flow.h:ℂ)*p.flow.r t*(p.rootRate t+p.flow.Y t/3)+
      p.forceRest t/(p.flow.r t:ℂ)^2) t := by
  have u := p.root_ne i
  apply ((((p.flow.m_d (p.live i)).ofReal_comp.mul (p.axis_d i)).mul
    (p.load_pair_d i)).div_const 3).congr_deriv
  simp only [Pi.mul_apply,p.average_root i,forceRest]
  push_cast
  rw [p.clock_form t]
  field_simp
  ring

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.force_prim_d
