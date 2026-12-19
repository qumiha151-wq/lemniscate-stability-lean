import BernoulliFlow.MultiplierWeights

/-! # Differentiating the polynomial weights in the lemniscate frame -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

namespace Bound

variable {u w : ℝ → ℝ} {t σ : ℝ}

theorem weightA (du : HasDerivAt u (σ*r*w t) t)
    (_dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fA (u x) (w x)) (σ*dA (u t) (w t)) t := by
  apply ((((hasDerivAt_const t (0.23433 : ℝ)).add
      ((du.pow 2).const_mul 0.06949)).add
      ((du.pow 4).const_mul (-0.43228))).add
      ((du.pow 6).const_mul 0.37365)).congr_deriv
  unfold dA;push_cast;ring

theorem weightB (du : HasDerivAt u (σ*r*w t) t)
    (_dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fB (u x) (w x)) (σ*dB (u t) (w t)) t := by
  apply (((du.const_mul 0.17340).add
      ((du.pow 3).const_mul 0.01080)).add
      ((du.pow 5).const_mul (-0.18699))).congr_deriv
  unfold dB;push_cast;ring

theorem weightC (du : HasDerivAt u (σ*r*w t) t)
    (dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fC (u x) (w x)) (σ*dC (u t) (w t)) t := by
  apply ((((du.const_mul (-0.94485)).mul dw).add
      (((du.pow 3).const_mul (-3.34378)).mul dw)).add
      (((du.pow 5).const_mul 1.94656).mul dw)).congr_deriv
  unfold dC;simp only [Pi.pow_apply];push_cast;ring

theorem weightD (du : HasDerivAt u (σ*r*w t) t)
    (dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fD (u x) (w x)) (σ*dD (u t) (w t)) t := by
  apply (((dw.const_mul (-0.72310)).add
      (((du.pow 2).const_mul 0.10880).mul dw)).add
      (((du.pow 4).const_mul (-1.03456)).mul dw)).congr_deriv
  unfold dD;simp only [Pi.pow_apply];push_cast;ring

theorem weightE (du : HasDerivAt u (σ*r*w t) t)
    (dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fE (u x) (w x)) (σ*dE (u t) (w t)) t := by
  apply (((du.const_mul 1.61666).mul dw).add
      (((du.pow 3).const_mul (-0.62379)).mul dw)).congr_deriv
  unfold dE;simp only [Pi.pow_apply];push_cast;ring

theorem weightF (du : HasDerivAt u (σ*r*w t) t)
    (dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fF (u x) (w x)) (σ*dF (u t) (w t)) t := by
  apply (((du.const_mul (-0.22177)).mul dw).add
      (((du.pow 3).const_mul 0.02633).mul dw)).congr_deriv
  unfold dF;simp only [Pi.pow_apply];push_cast;ring

theorem weightG (du : HasDerivAt u (σ*r*w t) t)
    (_dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fG (u x) (w x)) (σ*dG (u t) (w t)) t := by
  apply ((((hasDerivAt_const t ((-4.10579) : ℝ)).add
      ((du.pow 2).const_mul 8.01015)).add
      ((du.pow 4).const_mul (-3.56847))).add
      ((du.pow 6).const_mul 0.22905)).congr_deriv
  unfold dG;push_cast;ring

theorem weightH (du : HasDerivAt u (σ*r*w t) t)
    (_dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fH (u x) (w x)) (σ*dH (u t) (w t)) t := by
  apply (((du.const_mul (-11.51957)).add
      ((du.pow 3).const_mul 0.03773)).add
      ((du.pow 5).const_mul 0.11012)).congr_deriv
  unfold dH;push_cast;ring

theorem weightI (du : HasDerivAt u (σ*r*w t) t)
    (dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fI (u x) (w x)) (σ*dI (u t) (w t)) t := by
  apply (((du.const_mul 5.04787).mul dw).add
      (((du.pow 3).const_mul 4.18159).mul dw)).congr_deriv
  unfold dI;simp only [Pi.pow_apply];push_cast;ring

theorem weightJ (du : HasDerivAt u (σ*r*w t) t)
    (dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fJ (u x) (w x)) (σ*dJ (u t) (w t)) t := by
  apply (((du.const_mul (-0.35523)).mul dw).add
      (((du.pow 3).const_mul 0.08169).mul dw)).congr_deriv
  unfold dJ;simp only [Pi.pow_apply];push_cast;ring

theorem weightK (du : HasDerivAt u (σ*r*w t) t)
    (dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fK (u x) (w x)) (σ*dK (u t) (w t)) t := by
  apply (((dw.const_mul 0.01612).add
      (((du.pow 2).const_mul (-0.80039)).mul dw)).add
      (((du.pow 4).const_mul 0.28010).mul dw)).congr_deriv
  unfold dK;simp only [Pi.pow_apply];push_cast;ring

theorem weightL (du : HasDerivAt u (σ*r*w t) t)
    (dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fL (u x) (w x)) (σ*dL (u t) (w t)) t := by
  apply (((du.const_mul 0.85548).mul dw).add
      (((du.pow 3).const_mul (-0.43694)).mul dw)).congr_deriv
  unfold dL;simp only [Pi.pow_apply];push_cast;ring

theorem weightM (du : HasDerivAt u (σ*r*w t) t)
    (_dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fM (u x) (w x)) (σ*dM (u t) (w t)) t := by
  apply (((du.const_mul 0.35041).add
      ((du.pow 3).const_mul (-0.56041))).add
      ((du.pow 5).const_mul 0.20999)).congr_deriv
  unfold dM;push_cast;ring

theorem weightN (du : HasDerivAt u (σ*r*w t) t)
    (_dw : HasDerivAt w (σ*(-2*r*u t^3)) t) :
    HasDerivAt (fun x => fN (u x) (w x)) (σ*dN (u t) (w t)) t := by
  apply (((du.const_mul 0.48454).add
      ((du.pow 3).const_mul (-1.07775))).add
      ((du.pow 5).const_mul 0.64217)).congr_deriv
  unfold dN;push_cast;ring

end Bound

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Bound.weightA
#print axioms BernoulliFlow.Contraction.Bound.weightN
