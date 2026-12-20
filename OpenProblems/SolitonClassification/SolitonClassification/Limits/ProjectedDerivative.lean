import SolitonClassification.Limits.ReducedVariation

/-! # Differentiate under the phase mean without differentiating the lifted angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

theorem averaged_d (q ψ : ℝ) (z : Phased.State) (u : ℝ) :
    HasDerivAt (fun t => mean (flux q (variation q ψ z u t)))
      (spin (2*ψ)*vector q z) 0 := by
  have v := variation_d q ψ z u
  have c := (mult_cd.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) v
  have h : (fun t => mean (flux q (variation q ψ z u t)))=
      (mult ∘ variation q ψ z u)*(fun t => reduced q (line q z t)) :=
    funext fun t => flux_mean q (line q z t) (ψ+t*u)
  rw [h]
  apply (c.mul (reduced_d q z)).congr_deriv
  rw [line_zero,reduced_zero,mul_zero,zero_add,Function.comp_apply,variation_zero]
  simp only [mult,base,rest,body,Complex.ofReal_one,one_mul]

theorem linear_mean (q ψ : ℝ) (z : Phased.State) (u : ℝ) :
    mean (fderiv ℝ (flux q) (base q ψ) (lift q z u))=
      spin (2*ψ)*vector q z := by
  have i := (strict q ψ).hasFDerivAt
  rw [←variation_zero q ψ z u] at i
  have d := phaseMean.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (i.comp_hasDerivAt (0:ℝ) (variation_d q ψ z u))
  simp only [Function.comp_def,phaseMean_eq,variation_zero] at d
  exact d.unique (averaged_d q ψ z u)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.averaged_d
#print axioms ClosedSimilarity.Limits.Selected.Response.linear_mean
