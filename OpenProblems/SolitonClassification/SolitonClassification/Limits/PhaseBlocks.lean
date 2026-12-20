import SolitonClassification.Limits.EvenProducts

/-! # Two six-dimensional spans for the coefficients of the second correction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def oddPart (a b c d e f : ℝ) : Wave :=
  a • (r*u^0)+b • (r*u^1)+c • (r*u^2)+d • (G*u^0)+e • (G*u^1)+f • (G*u^2)

def evenPart (a b c d e f : ℝ) : Wave :=
  a • (U*u^0)+b • (U*u^1)+c • (U*u^2)+d • (U*u^3)+e • (vW*r*u^0)+f • (vW*r*u^1)

variable (a b c d e f : ℝ)

theorem odd_reflect : reflect (oddPart a b c d e f)= -oddPart a b c d e f := by
  simp only [oddPart,map_add,map_smul,reflected_mul,reflected_pow,
    reflect_r,reflect_G,reflect_u,neg_mul,smul_neg,neg_add_rev]
  abel

theorem even_reflect : reflect (evenPart a b c d e f)=evenPart a b c d e f := by
  simp only [evenPart,map_add,map_smul,reflected_mul,reflected_pow,
    reflect_U,reflect_v,reflect_r,reflect_u,neg_mul_neg]

theorem even_flip : flip (evenPart a b c d e f)= -evenPart a b c d e f := by
  simp only [evenPart,map_add,map_smul,map_mul,map_pow,
    flip_U,flip_v,flip_r,flip_u,neg_mul,smul_neg,neg_add_rev]
  abel

theorem odd_mean : avg (oddPart a b c d e f)=0 := odd_zero (odd_reflect _ _ _ _ _ _)
theorem even_mean : avg (evenPart a b c d e f)=0 := flip_zero (even_flip _ _ _ _ _ _)

theorem pair_r_even : pair r (evenPart a b c d e f)=0 := by
  rw [pair_comm];exact pair_odd (even_reflect _ _ _ _ _ _) reflect_r

theorem pair_G_even : pair G (evenPart a b c d e f)=0 := by
  rw [pair_comm];exact pair_odd (even_reflect _ _ _ _ _ _) reflect_G

theorem pair_U_odd (j : ℕ) : pair (U*u^j) (oddPart a b c d e f)=0 :=
  pair_odd (by rw [reflected_mul,reflected_pow,reflect_U,reflect_u]) (odd_reflect _ _ _ _ _ _)

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.odd_mean
#print axioms ClosedSimilarity.Limits.Selected.even_mean
#print axioms ClosedSimilarity.Limits.Selected.pair_U_odd
