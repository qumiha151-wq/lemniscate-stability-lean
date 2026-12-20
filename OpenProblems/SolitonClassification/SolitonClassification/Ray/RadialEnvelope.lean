import SolitonClassification.Ray.TwoWeights

/-! # An explicit exponential envelope from the two ends -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem envelope {r : ℝ} (i : r ∈ Icc L R) :
    (x.jet r).E ≤ 18*q^2*fade r R^2 + q^2/500000 * fade L r^2 := by
  have p := (x.jet R).PE.trans ((x.jet R).EW.trans (h.bound (right_mem_Icc.mpr h.order)))
  have j := (x.jet L).JE.trans ((x.jet L).EW.trans h.initial)
  have a := (h.backward i).trans (mul_le_mul_of_nonneg_right p (sq_nonneg _))
  have b := (h.restrict i).forward.trans (mul_le_mul_of_nonneg_right j (sq_nonneg _))
  linarith only [a,b,(x.jet r).pair]

theorem coordinate {r y : ℝ} (i : r ∈ Icc L R) (u : y^2 ≤ (x.jet r).E) :
    |y| ≤ 5*q*(fade L r + fade r R) := by
  have p := h.positive
  have v : y^2 ≤ (5*q*(fade L r + fade r R))^2 := by
    apply (u.trans (h.envelope i)).trans
    linarith only [sq_nonneg (q*fade r R),sq_nonneg (q*fade L r),
      mul_nonneg (sq_nonneg q) (mul_pos (fade_pos L r) (fade_pos r R)).le]
  exact (sq_le_sq.mp v).trans (le_of_eq (abs_of_pos
    (mul_pos (by positivity) (add_pos (fade_pos _ _) (fade_pos _ _)))))

theorem deviation {r : ℝ} (i : r ∈ Icc L R) :
    (x.jet r).Z ≤ (x.jet r).A/10000 + q^2/10^6 := by
  have a := (x.jet L).JE.trans ((x.jet L).EW.trans h.initial)
  have j := (h.restrict i).forward.trans (mul_le_mul_of_nonneg_right a (sq_nonneg _))
  have b : fade L r ^ 2 ≤ 1 :=
    pow_le_one₀ (fade_pos _ _).le (fade_le (by linarith [h.start]) i.1)
  have n := j.trans (mul_le_mul_of_nonneg_left b (by positivity))
  unfold Jet.J at n
  linarith only [n]

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Strip.envelope
#print axioms ClosedSimilarity.Limits.Ray.Strip.coordinate
#print axioms ClosedSimilarity.Limits.Ray.Strip.deviation
