import SolitonClassification.Ray.BearingError

/-! # A primitive for the two exponential errors and the central angular offset -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def allowance (L R r : ℝ) :=
  3*(1+fade r R - fade L r) + r^3*middleLoss L R

def cost (L R r : ℝ) :=
  3*r^3*(fade L r + fade r R) + 3*r^2*middleLoss L R

theorem allowance_d (L R r : ℝ) : HasDerivAt (allowance L R) (cost L R r) r := by
  apply (((((fade_left r R).const_add 1).sub (fade_right L r)).const_mul 3).add
    (((hasDerivAt_id' r).pow 3).mul_const (middleLoss L R))).congr_deriv
  simp [cost]
  ring

theorem allowance_start {L : ℝ} (p : 0 ≤ L) (R : ℝ) : 0 ≤ allowance L R L := by
  unfold allowance
  rw [fade_self,add_sub_cancel_left]
  exact add_nonneg (by have := fade_pos L R; positivity)
    (mul_nonneg (by positivity) (middle_pos L R).le)

theorem allowance_bound {L R r : ℝ} (l : 1000 ≤ L) (h : 2*L ≤ R) (i : r ∈ Icc L R) :
    allowance L R r ≤ 6 + 32*L^4 := by
  have p : 0 ≤ r := by linarith [i.1]
  have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p i.2 3) (middle_pos L R).le
  unfold allowance
  linarith only [u,middle_bound l h,fade_pos L r,fade_le p i.2]

namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem cost_bound (m : 2*L ≤ R) {r : ℝ} (i : r ∈ Icc L R) :
    ‖(3*r^2:ℝ) • (x.T (r^3) - unitDir (x.bearing R))‖ ≤ cost L R r := by
  have z : 1 ≤ r := by linarith [i.1,h.start]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 3*r^2)]
  have u := mul_le_mul_of_nonneg_left (h.tangent m i) (by positivity : 0 ≤ 3*r^2)
  have y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ z (by decide : (2:ℕ) ≤ 3))
    (add_pos (fade_pos L r) (fade_pos r R)).le
  unfold cost
  linarith only [u,y]
end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.allowance_d
#print axioms ClosedSimilarity.Limits.Ray.Strip.cost_bound
