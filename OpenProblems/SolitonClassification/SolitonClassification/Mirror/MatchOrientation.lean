import SolitonClassification.Mirror.RelatedAngles

/-! # Preservation of the curvature sign in positive orientation -/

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

namespace Rates
variable {p q : Journey} {s r δ σ τ : ℝ} {N M d : ℕ}
    (w : Wind σ N M d p) (z : Wind τ N M d q)
    (h : Rates p q s r δ) (u : r≠0) (v : δ≠0) (b : p.Primitive)
include h u v b w z

theorem signed : τ*p.length=r*δ*σ*q.length := by
  have k := h.ratio u v b
  have e : (N:ℝ)≠0 := by exact_mod_cast w.winding.ne'
  apply mul_right_cancel₀ (show (N:ℝ)*(2*π)≠0 by positivity)
  linear_combination (d:ℝ)*k-p.length*z.turn+r*δ*q.length*w.turn

theorem positive : 0<τ*σ*p.k s := by
  have e := h 0
  rw [mul_zero,add_zero] at e
  apply pos_of_mul_pos_right _ p.length_pos.le
  have t : p.length*(τ*σ*p.k s)=q.length*q.k 0 := by
    rw [e]
    linear_combination σ*p.k s*(h.signed w z u v b)+r*δ*q.length*p.k s*w.sign.sq
  rw [t]
  exact mul_pos q.length_pos q.k_pos

end Rates

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Rates.signed
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Rates.positive
