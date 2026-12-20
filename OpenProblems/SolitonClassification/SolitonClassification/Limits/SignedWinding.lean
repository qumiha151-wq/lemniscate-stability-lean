import SolitonClassification.Limits.CircularError

/-! # The sign in the moment calculation is the sign of winding -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Ellipse
variable {Y W : ℝ → ℂ} (e : Ellipse Y W)

theorem nonflip {σ : ℝ} (i : σ=1 ∨ σ= -1) (x : ℝ) :
    spin (σ*Real.arctan x)≠ -1 := by
  intro v
  rw [spin_sign i] at v
  have b := congrArg Complex.re v
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero,Complex.neg_re,Complex.one_re] at b
  linarith only [b,Real.cos_arctan_pos x]

include e

theorem signed_orientation {σ : ℝ} (j : Signed Y W σ) (t : ℝ) :
    axis W t≠ -(spin (σ*angleFrom W 0 t)*axis W 0) := by
  have a : axis W 0≠0 := norm_ne_zero_iff.mp ((axis_unit (e.live 0)).trans_ne one_ne_zero)
  have b : spin (σ*angleFrom W 0 t)≠0 :=
    norm_ne_zero_iff.mp ((spin_unit _).trans_ne one_ne_zero)
  rw [e.direction j,polar,Bearing.beta,mul_add,spin_add,←neg_mul]
  intro h
  have v := mul_right_cancel₀ a h
  rw [←mul_neg_one] at v
  exact nonflip j.1 _ (mul_left_cancel₀ b v)

end Ellipse

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.nonflip
#print axioms ClosedSimilarity.Limits.Ellipse.signed_orientation
