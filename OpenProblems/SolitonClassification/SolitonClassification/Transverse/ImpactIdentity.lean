import SolitonClassification.Transverse.ImpactScale

/-! # The scaled transverse quantity is an exact function of the inner state -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open GlobalSupport

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem cross_formula (t : ℝ) :
    p.cross t = (p.flow.K t^2/2*(-p.flow.F t)-p.flow.J t*p.support t)/p.flow.r t := by
  have u : p.flow.T t*conj (p.flow.T t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,p.flow.unit];simp
  have b : conj (p.rootVector t)*p.flow.Y t =
      (((p.flow.K t:ℂ)^2/2-p.flow.J t*Complex.I)*
        ((p.support t:ℂ)-p.flow.F t*Complex.I))/(p.flow.r t:ℂ) := by
    rw [rootVector,Motion.W,p.frameY]
    simp only [map_div₀,map_add,map_mul,map_pow,map_ofNat,Complex.conj_ofReal,Complex.conj_I,
      mul_neg,← sub_eq_add_neg,div_mul_eq_mul_div]
    congr 1
    linear_combination ((p.flow.K t:ℂ)^2/2-p.flow.J t*Complex.I)*
      ((p.support t:ℂ)-p.flow.F t*Complex.I)*u
  rw [cross,b,Complex.div_ofReal_im]
  simp [pow_two,Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im,Complex.div_ofNat_re]
  ring

theorem inner_area (x : ℝ) :
    innerArea (p.innerState x) = p.z.R^4*(p.flow.K (p.innerTime x)^2/2*
        (-p.flow.F (p.innerTime x))-p.flow.J (p.innerTime x)*p.support (p.innerTime x)) := by
  have b : p.innerState x 2 = -p.flow.F (p.innerTime x) := by
    simp [innerState,markTime,flow,Run.motion,neg_div]
  rw [innerArea,p.inner_K,p.inner_V,b,show p.innerState x 3=p.support (p.innerTime x) from rfl]
  ring

theorem scaled_impact (x : ℝ) : p.scaledCross (p.innerTime x) = impact (p.innerState x) := by
  rw [scaledCross,p.cross_formula,impact,p.inner_area,p.inner_root,
    show p.z.R^4=(p.z.R^2)^2 by ring]
  have := p.z.pos
  rw [sq (p.z.R^2),mul_assoc, mul_div_mul_left _ _ (by positivity : p.z.R^2 ≠ 0),mul_div_assoc]

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.scaled_impact
