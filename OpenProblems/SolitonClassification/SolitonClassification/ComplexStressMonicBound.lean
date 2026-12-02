import SolitonClassification.IntegralCurvatureRegularity
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Complex Set Filter Metric
open scoped Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress

theorem monic_root_bound {n : ℕ} (pn : 0<n) {k : ℂ} (A : Fin n→ℂ)
    (law : k^n+∑i,A i*k^(i:ℕ)=0) : ‖k‖≤max 1 (∑i,‖A i‖) := by
  by_cases small : ‖k‖≤1
  · exact small.trans (le_max_left ..)
  have big : 1≤‖k‖ := (lt_of_not_ge small).le
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pn.ne'
  have eq : k^(m+1) = -(∑i,A i*k^(i:ℕ)) := eq_neg_of_add_eq_zero_left law
  have est : ‖k‖^(m+1)≤(∑i,‖A i‖)*‖k‖^m := by
    calc ‖k‖^(m+1) = ‖∑i,A i*k^(i:ℕ)‖ := by rw [←norm_pow,eq,norm_neg]
         _ ≤ ∑i,‖A i*k^(i:ℕ)‖ := norm_sum_le _ _
         _ ≤ ∑i,‖A i‖*‖k‖^m := by
           apply Finset.sum_le_sum
           intro i _
           rw [norm_mul,norm_pow]
           exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ big (Nat.le_of_lt_succ i.isLt)) (norm_nonneg _)
         _ = _ := (Finset.sum_mul ..).symm
  rw [pow_succ'] at est
  exact (le_of_mul_le_mul_right est (pow_pos (zero_lt_one.trans_le big) _)).trans (le_max_right ..)

theorem compact_monic_bound {n : ℕ} (pn : 0<n) (A : Fin n→ℂ→ℂ)
    (ha : ∀i z,ContinuousAt (A i) z) {R : ℝ} (pos : 0<R) :
    ∃M : ℝ,∀z∈closedBall (0:ℂ) R,∀k : ℂ,k^n+∑i,A i z*k^(i:ℕ)=0 → ‖k‖≤M := by
  let F:=fun z=>max 1 (∑i,‖A i z‖)
  have ct : Continuous F := by
    apply continuous_const.max
    apply continuous_finsetSum
    intro i _
    exact (continuous_iff_continuousAt.mpr (ha i)).norm
  obtain ⟨z,_,hz⟩:=(isCompact_closedBall (0:ℂ) R).exists_isMaxOn ⟨0,mem_closedBall_self pos.le⟩ ct.continuousOn
  exact ⟨F z,fun y hy k law=>(monic_root_bound pn (fun i=>A i y) law).trans (hz hy)⟩

end ClosedSimilarity.ComplexStress

