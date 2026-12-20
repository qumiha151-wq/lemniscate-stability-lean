import SolitonClassification.Transverse.AreaDerivative

/-! # An exact differential correction for the transverse area -/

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

def crossPrim (s : ℝ) :=
  conj (p.forcePrim s)*p.flow.Y s + conj (p.flow.W s)*p.pathPrim s

def crossRest (s : ℝ) :=
  conj (p.forceRest s)*p.flow.Y s + (p.flow.r s:ℂ)^2*conj (p.forcePrim s)*p.flow.T s +
  (p.flow.r s:ℂ)^2*conj (p.flow.F s*Complex.I*p.flow.T s)*p.pathPrim s +
  conj (p.flow.W s)*p.pathRest s

theorem cross_prim_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.crossPrim ((p.flow.h:ℂ)*p.flow.r t*p.crossRate t+
      p.crossRest t/(p.flow.r t:ℂ)^2) t := by
  have u := p.root_ne i
  apply (((conjugate_d (p.force_prim_d i)).mul (p.flow.dY t)).add
    ((conjugate_d (p.flow.W_d t)).mul (p.path_prim_d i))).congr_deriv
  unfold crossRate crossRest impulse reaction
  simp only [map_add,map_div₀,map_pow,map_mul,Complex.conj_ofReal]
  field_simp
  ring

theorem im_prim_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt (fun x => (p.crossPrim x).im)
      (p.flow.h*p.flow.r t*(p.crossRate t).im + (p.crossRest t).im/(p.flow.r t)^2) t := by
  apply (imag_d (p.cross_prim_d i)).congr_deriv
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.add_im,Complex.div_ofReal_im,
    Complex.im_ofReal_mul]

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.im_prim_d
