import SolitonClassification.Mirror.ScaledForce

/-! # The companion discrepancy is affine and its product with curvature is constant -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

namespace Change
open ShapeMoments.Shooting
variable {p q : Profile} {δ s r : ℝ} (h : Change p q δ s r)
include h

omit h in
def difference (p q : Profile) (s r t : ℝ) := companion q t-r^3*companion p (s+r*t)

theorem invariant (t : ℝ) : q.c.k t*difference p q s r t=q.b-r^4*δ*p.b := by
  rw [difference,mul_sub,h.law]
  have e := h.differentiated t
  rw [h.law] at e
  linear_combination e

theorem constant_slope (t : ℝ) :
    HasDerivAt (difference p q s r) (q.a-r^4*p.a) t := by
  apply ((companion_d q t).sub
    (((companion_d p _).comp t (label_rate s r t)).const_mul (r^3))).congr_deriv
  rw [h.law,h.force,label]
  linear_combination -r^4*p.c.k (s+r*t)*p.c.force (s+r*t)*h.sign.sq

theorem affine (t : ℝ) : difference p q s r t=
    difference p q s r 0+(q.a-r^4*p.a)*t := by
  let f (x : ℝ) := difference p q s r x-(q.a-r^4*p.a)*x
  have d (x : ℝ) : HasDerivAt f 0 x := by
    apply ((h.constant_slope x).sub ((hasDerivAt_id' x).const_mul (q.a-r^4*p.a))).congr_deriv
    ring
  have u := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) t 0
  simp only [f,mul_zero,sub_zero] at u
  exact sub_eq_iff_eq_add.mp u

end Change

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.invariant
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.affine
