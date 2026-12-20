import SolitonClassification.Ray.LineError

/-! # A tangent bound relative to the direction at the middle of the arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def Shot.bearing (x : Shot) (R : ℝ) := x.θ ((R/2)^3)

def middleLoss (L R : ℝ) := fade L (R/2) + fade (R/2) R

theorem middle_pos (L R : ℝ) : 0 < middleLoss L R := add_pos (fade_pos _ _) (fade_pos _ _)

theorem middle_bound {L R : ℝ} (l : 1000 ≤ L) (m : 2*L ≤ R) :
    R^3*middleLoss L R ≤ 32*L^4 := by
  have a := fade_power l (show L ≤ R/2 by linarith)
  have b := fade_far (show 0 ≤ R/2 by linarith) (show 2*(R/2) ≤ R by linarith)
  have d : R^3 ≤ R^4 := pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide)
  have c := mul_le_mul_of_nonneg_right d (middle_pos L R).le
  have y : 1 ≤ L^4 := one_le_pow₀ (by linarith)
  unfold middleLoss at *
  linarith only [c,a,b,y]

namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem tangent (m : 2*L ≤ R) {r : ℝ} (i : r ∈ Icc L R) :
    ‖x.T (r^3) - unitDir (x.bearing R)‖ ≤ fade L r + fade r R + middleLoss L R := by
  apply (unit_dist _ _).trans
  have b : L ≤ R/2 := by linarith
  have d : R/2 ≤ R := by linarith [h.start]
  have y : 15*q ≤ 1 := by linarith only [h.size]
  unfold middleLoss Shot.bearing
  rcases le_total r (R/2) with v | v
  · rw [abs_sub_comm]
    have a := h.angle i.1 v d
    have t := mul_le_mul_of_nonneg_right y (add_pos (fade_pos L r) (fade_pos (R/2) R)).le
    linarith only [a,t,fade_pos r R,fade_pos L (R/2)]
  · have a := h.angle b v i.2
    have t := mul_le_mul_of_nonneg_right y (add_pos (fade_pos L (R/2)) (fade_pos r R)).le
    linarith only [a,t,fade_pos L r,fade_pos (R/2) R]

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.middle_bound
#print axioms ClosedSimilarity.Limits.Ray.Strip.tangent
