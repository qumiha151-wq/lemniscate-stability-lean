import BernoulliFlow.WeightRule
import BernoulliFlow.LocalDensity

/-! # Exact derivative of the auxiliary scalar -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

namespace Bound

theorem phi_d {u w y h z e : ℝ → ℝ} {t σ g : ℝ}
    (du : HasDerivAt u (σ*r*w t) t) (dw : HasDerivAt w (σ*(-2*r*u t^3)) t)
    (dy : HasDerivAt y (σ*g) t) (dh : HasDerivAt h (σ*y t) t)
    (dz : HasDerivAt z (σ*(vel (w t)*h t)) t) (de : HasDerivAt e (σ*h t) t) :
    HasDerivAt (fun x => phi (u x) (w x) (y x) (h x) (z x) (e x))
      (σ*divergence (u t) (w t) (h t) (y t) (h t) (z t) g (e t)) t := by
  apply (((((((((((((((((weightA du dw).const_mul (-2)).mul dh).mul dy).add
      ((((weightB du dw).const_mul (-2)).mul dz).mul dy)).add
      ((weightC du dw).mul (dh.pow 2))).add
      (((weightD du dw).mul dh).mul dz)).add
      ((weightE du dw).mul (dz.pow 2))).add
      ((((weightF du dw).const_mul (-2)).mul de).mul dy)).add
      (((weightG du dw).mul dh).mul de)).add
      (((weightH du dw).mul dz).mul de)).add
      ((weightI du dw).mul (de.pow 2))).add
      ((weightJ du dw).mul (dy.pow 2))).add
      ((weightK du dw).mul (dh.pow 3))).add
      (((weightL du dw).mul (dh.pow 2)).mul dz)).add
      (((weightM du dw).mul (dh.pow 2)).mul dy)).add
      (((weightN du dw).mul (dh.pow 2)).mul de)).congr_deriv
  unfold divergence;simp only [Pi.pow_apply,Pi.mul_apply];push_cast;ring

end Bound

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Bound.phi_d
