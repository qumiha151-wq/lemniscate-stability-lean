import SolitonClassification.Limits.CubicVariation

/-! # The directional derivative in body coordinates retains the constant size mode -/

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

theorem reduced_d (q : ℝ) (z : Phased.State) :
    HasDerivAt (fun t => reduced q (line q z t)) (vector q z) 0 := by
  have y := Phased.right_d (Phased.left_d (line_d q z))
  have w := Phased.left_d (Phased.right_d (line_d q z))
  have u : ((line q z 0).2.1:ℂ)≠0 := by
    rw [line_zero];exact Complex.ofReal_ne_zero.mpr one_ne_zero
  apply (((w.ofReal_comp.inv u).mul (cubic_d q z)).sub
    ((y.ofReal_comp.const_mul (lead q:ℂ)).mul_const Complex.I)).congr_deriv
  simp only [Pi.inv_apply,line_zero,cubic,Cubic.im,Cubic.re,rest,body,vector,tangent,
    lead,bend,size]
  push_cast
  ring

def variation (q ψ : ℝ) (z : Phased.State) (u t : ℝ) : Input :=
  ((line q z t,ψ+t*u),0)

theorem variation_d (q ψ : ℝ) (z : Phased.State) (u : ℝ) :
    HasDerivAt (variation q ψ z u) (lift q z u) 0 :=
  ((line_d q z).prodMk ((hasDerivAt_mul_const u).const_add ψ)).prodMk
    (hasDerivAt_const 0 (0:Forcing))

theorem variation_zero (q ψ : ℝ) (z : Phased.State) (u : ℝ) :
    variation q ψ z u 0=base q ψ := by simp [variation,base,line_zero]

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.reduced_d
#print axioms ClosedSimilarity.Limits.Selected.Response.variation_d
#print axioms ClosedSimilarity.Limits.Selected.Response.variation_zero
