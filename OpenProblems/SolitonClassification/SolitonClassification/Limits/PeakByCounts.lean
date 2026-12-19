import SolitonClassification.Limits.RecoverPeak

/-! # Inflection count and winding determine the peak to bounded error, also on covers -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem exact_frequency : fastTurn*kappaStar=π := by
  rw [fastTurn,fastLength,←kappa_value]
  have i := cycle_pos
  have j := omega0_pos
  field_simp
  linear_combination Real.sq_sqrt (by norm_num : (0:ℝ)≤2)

theorem period_arithmetic {n : ℕ} {t : ℝ} {m : ℤ}
    (i : 0<n) (a : n*t=m*(2*π)) (b : t≠0) :
    m≠0 ∧ fastTurn/(|t|)=((2*n:ℕ):ℝ)/(4*kappaStar* |(m:ℝ)|) := by
  have h := congrArg abs a
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤n),
    abs_of_pos (by positivity : (0:ℝ)<2*π)] at h
  have u := abs_pos.mpr b
  have y : 0< |(m:ℝ)| := pos_of_mul_pos_left (h ▸ mul_pos (by positivity) u) (by positivity)
  refine ⟨by exact_mod_cast (abs_pos.mp y),?_⟩
  have l := kappa_pos
  push_cast
  rw [div_eq_div_iff u.ne' (by positivity)]
  linear_combination 4*(|(m:ℝ)|)*exact_frequency - 2*h

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.period_arithmetic
