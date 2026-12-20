import SolitonClassification.Mirror.RelatedShifts

/-! # Tracking the sign of the turning number through scale, reflection and relabelling -/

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

open Phased

theorem heading_deriv (p : Journey) (t : ℝ) : HasDerivAt p.headingAt (p.k t) t := by
  rw [show p.headingAt=cumulative p.k from funext p.heading_integral]
  exact cumulative_d p.k_c t

namespace Rates
variable {p q : Journey} {s r δ : ℝ} (h : Rates p q s r δ)
include h

theorem drift (x : ℝ) :
    q.headingAt x=δ*(p.headingAt (s+r*x)-p.headingAt s) := by
  let F (t : ℝ) := q.headingAt t-δ*p.headingAt (s+r*t)
  have d (t : ℝ) : HasDerivAt F 0 t := by
    apply ((heading_deriv q t).sub
      (((heading_deriv p _).comp t (ShapeMoments.Shooting.label_rate s r t)).const_mul δ)).congr_deriv
    rw [h,ShapeMoments.Shooting.label];ring
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) x 0
  simp only [F,mul_zero,add_zero,q.heading_zero] at e
  linarith

theorem ratio (u : r≠0) (d : δ≠0) (b : p.Primitive) :
    q.turn*p.length=r*δ*(p.turn*q.length) := by
  obtain ⟨m,e⟩ := (periods_iff p b).mp (h.translate u d)
  have v := h.drift q.length
  have k := q.heading_step 0
  rw [zero_add,q.heading_zero,zero_add] at k
  rw [e,integer_drift p.heading_step,k,add_sub_cancel_left] at v
  rw [v]
  linear_combination -δ*p.turn*e

end Rates

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Rates.drift
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Rates.ratio
