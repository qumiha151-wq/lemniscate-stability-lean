import SolitonClassification.Limits.TiltCoordinates

/-! # Compute the angular speed from the signed area of the two coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Bearing
variable {t : ℝ} (d : 0<t)

include d

theorem rate (x : ℝ) : HasDerivAt (beta t) (t/ovalWeight t x^2) x := by
  have k := weight d x
  have h : DifferentiableAt ℝ (ovalWeight t) x := by
    have a : 0<cos x^2+t^2*sin x^2 := by rw [←weight_sq];positivity
    unfold ovalWeight
    fun_prop (disch:=positivity)
  have b : DifferentiableAt ℝ (beta t) x :=
    ((smooth d x).differentiableAt (by norm_num)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have u := h.hasDerivAt.mul b.hasDerivAt.cos
  have v := h.hasDerivAt.mul b.hasDerivAt.sin
  rw [show ovalWeight t*(fun y => cos (beta t y))=cos from funext fun y => (point d y).1] at u
  rw [show ovalWeight t*(fun y => sin (beta t y))=(fun y => t*sin y)
    from funext fun y => (point d y).2] at v
  have i := u.unique (hasDerivAt_cos x)
  have j := v.unique ((hasDerivAt_sin x).const_mul t)
  apply b.hasDerivAt.congr_deriv
  rw [eq_div_iff (by positivity)]
  have c := cos_sq_add_sin_sq x
  rw [←(point d x).1] at j c
  linear_combination
    (ovalWeight t x*cos (beta t x))*j - (ovalWeight t x*sin (beta t x))*i +
    sin x*(point d x).2 + t*c -
    deriv (beta t) x*ovalWeight t x^2*cos_sq_add_sin_sq (beta t x)

end Bearing

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Bearing.rate
