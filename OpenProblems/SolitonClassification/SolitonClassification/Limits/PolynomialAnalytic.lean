import SolitonClassification.Limits.PolynomialReflection

/-! # Analyticity in the uniform norm, without differentiating an ODE solver -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem normal_cd : ContDiff ℝ ω normal := by unfold normal;fun_prop
theorem time_cd : ContDiff ℝ ω slowTime := by unfold slowTime;fun_prop

theorem spin_cd : ContDiff ℝ ω spinRate := by
  have := normal_cd
  have := time_cd
  unfold spinRate
  fun_prop

theorem x_cd : ContDiff ℝ ω xRate := by
  have := time_cd
  have := spin_cd
  unfold xRate;fun_prop

theorem update_cd : ContDiff ℝ ω update := by
  have := normal_cd
  have := time_cd
  have := spin_cd
  have := x_cd
  unfold update yRate uRate correction
  fun_prop

theorem residual_cd : ContDiff ℝ ω residual := by
  have := update_cd
  unfold residual base
  fun_prop

theorem rev_c : Continuous rev := by unfold rev;fun_prop

theorem rev_base (y : ℝ) : rev (base y)=base y := by simp [rev,base,reflect_one]

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.residual_cd
