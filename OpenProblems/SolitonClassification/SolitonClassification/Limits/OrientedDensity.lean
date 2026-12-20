import SolitonClassification.Limits.BodyComponents

/-! # The imaginary drift in the observed ellipse is an oriented quartic -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Ellipse
variable {Y W : ℝ → ℂ} (e : Ellipse Y W)

open Convergence

theorem signed_cubic {σ : ℝ} (i : σ=1 ∨ σ= -1) (t b : ℝ) :
    (spin (σ*b)^2*cubic (x t b) (σ*y t b)).im=σ*imagPart t b := by
  have k : σ^2=1 := by rcases i with rfl|rfl <;> norm_num
  rw [sq,←spin_add,show σ*b+σ*b=σ*(2*b) by ring,spin_sign i,cubic]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,
    sub_zero,add_zero]
  rw [Cubic.re,Cubic.im,mul_pow,k,imagPart,Cubic.re,Cubic.im]
  ring

variable {σ : ℝ} (h : Signed Y W σ)
include e h

theorem components (s : ℝ) :
    (observed Y W).x s=x (ratio Y) (polar Y W s) ∧
    (observed Y W).y s=σ*y (ratio Y) (polar Y W s) := by
  simp only [observed,e.quotient h]
  exact Bearing.rotation e.ratio_bounds.1 h.1 (radius_pos (e.live s)) _

theorem density (s : ℝ) :
    ((observed Y W).density s).im=
      σ*imagPart (ratio Y) (polar Y W s)/radius W s^3 := by
  rw [Slow.density,(e.components h s).1,(e.components h s).2,mul_assoc,
    show (observed Y W).axis s=spin (σ*polar Y W s)^2 from congrArg (·^2) (e.relative h s),
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    signed_cubic h.1]
  change 1/radius W s/‖W s‖*_=_
  rw [←radius_sq]
  ring

end Ellipse

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.signed_cubic
#print axioms ClosedSimilarity.Limits.Ellipse.components
#print axioms ClosedSimilarity.Limits.Ellipse.density
