import SolitonClassification.Limits.SmoothFlux

/-! # Linearize the cubic itself before applying the clock or heading -/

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

def line (q : ℝ) (z : Phased.State) (t : ℝ) := rest q+t • tangent q z

theorem line_zero (q : ℝ) (z : Phased.State) : line q z 0=rest q := by simp [line]

theorem line_d (q : ℝ) (z : Phased.State) :
    HasDerivAt (line q z) (tangent q z) 0 := by
  simpa only [one_smul] using!
    ((hasDerivAt_id' (0:ℝ)).smul_const (tangent q z)).const_add (rest q)

theorem re_d {x y : ℝ → ℝ} {q a b : ℝ} (i : HasDerivAt x a 0) (j : HasDerivAt y b 0)
    (e : x 0=0) (r : y 0=q) :
    HasDerivAt (fun t => drift.re (x t) (y t)) (longitudinal q*a) 0 := by
  apply (i.mul ((((i.pow 2).const_mul drift.B).const_add drift.A).add
    ((j.pow 2).const_mul drift.C))).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply,longitudinal,e,r]
  ring

theorem im_d {x y : ℝ → ℝ} {q a b : ℝ} (i : HasDerivAt x a 0) (j : HasDerivAt y b 0)
    (e : x 0=0) (r : y 0=q) :
    HasDerivAt (fun t => drift.im (x t) (y t)) (transverse q*b) 0 := by
  apply (j.mul ((((i.pow 2).const_mul drift.R).const_add drift.P).add
    ((j.pow 2).const_mul drift.S))).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply,transverse,e,r]
  norm_num
  ring

theorem cubic_d (q : ℝ) (z : Phased.State) :
    HasDerivAt (fun t => cubic (line q z t).1.1 (line q z t).1.2)
      (((longitudinal q*Phased.X z:ℝ):ℂ)+((transverse q*bend q z:ℝ):ℂ)*Complex.I) 0 := by
  have x := Phased.left_d (Phased.left_d (line_d q z))
  have y := Phased.right_d (Phased.left_d (line_d q z))
  have a : (line q z 0).1.1=0 := by rw [line_zero];rfl
  have b : (line q z 0).1.2=q := by rw [line_zero];rfl
  exact (re_d x y a b).ofReal_comp.add ((im_d x y a b).ofReal_comp.mul_const _)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.line_d
#print axioms ClosedSimilarity.Limits.Selected.Response.cubic_d
