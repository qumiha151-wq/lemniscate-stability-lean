import SolitonClassification.Ray.AngleTransport

/-! # Polynomial bounds on the exponential tails -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem fade_power {a b : ℝ} (p : 1000 ≤ a) (o : a ≤ b) :
    b^4*fade a b ≤ a^4 := by
  have v : 0 ≤ a := by linarith
  have t : 0 ≤ clock4 b - clock4 a := by
    unfold clock4
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ v o 4) (by norm_num))
  have w : 4 ≤ a^4 := by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) p 4]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (clock4 b-clock4 a))
    (by positivity : 0 ≤ a^4)
  have u := mul_le_mul_of_nonneg_right w t
  rw [fade,← neg_sub,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  unfold clock4 at *
  linarith only [h,u]

theorem fade_far {r R : ℝ} (p : 0 ≤ r) (b : 2*r ≤ R) : r^4*fade r R ≤ 1 := by
  rw [fade,← neg_sub,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  rw [one_mul]
  apply le_trans _ (Real.add_one_le_exp _)
  unfold clock4
  linarith only [pow_le_pow_left₀ (by positivity) b 4,show 0 ≤ r^4 by positivity]

namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem front {r y : ℝ} (l : L ≤ r) (b : 2*r ≤ R) (u : y^2 ≤ (x.jet r).E) :
    r^4*|y| ≤ 10*q*L^4 := by
  have p : 0 ≤ r := by linarith [h.start]
  have n := h.positive
  have i : r ∈ Icc L R := ⟨l,by linarith⟩
  have w : 1 ≤ L^4 := one_le_pow₀ (by linarith [h.start])
  linarith only [mul_le_mul_of_nonneg_left (h.coordinate i u) (by positivity : 0 ≤ r^4),
    mul_le_mul_of_nonneg_left (fade_power h.start l) n.le,
    mul_le_mul_of_nonneg_left ((fade_far p b).trans w) n.le]

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.fade_power
#print axioms ClosedSimilarity.Limits.Ray.fade_far
#print axioms ClosedSimilarity.Limits.Ray.Strip.front
