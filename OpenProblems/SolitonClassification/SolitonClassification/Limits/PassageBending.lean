import SolitonClassification.Limits.SumDuration
import SolitonClassification.Limits.MinimumBending

/-! # The cubic bending cost of one traversal -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem magnitude (h : c∈centers Y W) (i : t∈Icc (leftEnd W c) (rightEnd W c)) :
    ‖W t‖=γ/3*(halfSpan W c^2-(t-c)^2) := by
  have l : |t-c|≤halfSpan W c := by
    rw [abs_le];unfold leftEnd rightEnd at i;constructor <;> linarith [i.1,i.2]
  have k := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs] at k
  rw [((a.passage h).2 _ i).2,norm_mul,axis_unit h.2,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (div_nonneg γ_pos.le (by norm_num)) (sub_nonneg.mpr k))]

theorem bending (h : c∈centers Y W) :
    (∫ x in leftEnd W c..rightEnd W c, γ*‖W x‖) = minEnergy*radius W c^3 := by
  let r := halfSpan W c
  let P (t : ℝ) := γ*(γ/3)*(r^2*(t-c)-(t-c)^3/3)
  have l := (inside h).1.trans (inside h).2
  have d (t) (i : t∈uIcc (leftEnd W c) (rightEnd W c)) :
      HasDerivAt P (γ*‖W t‖) t := by
    rw [uIcc_of_le l.le] at i
    rw [a.magnitude h i]
    have j := (hasDerivAt_id' t).sub_const c
    apply (((j.const_mul (r^2)).sub ((j.pow 3).div_const 3)).const_mul (γ*(γ/3))).congr_deriv
    dsimp only [r];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((a.wc.norm.const_mul γ).intervalIntegrable _ _)]
  have v : radius W c = r*omega0 := (div_mul_cancel₀ _ omega0_pos.ne').symm
  dsimp only [P]
  rw [v,←freq,minEnergy,D,leftEnd,rightEnd]
  dsimp only [r]
  ring

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.magnitude
#print axioms ClosedSimilarity.Limits.Chain.bending
