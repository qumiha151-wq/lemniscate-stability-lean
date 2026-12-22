import Migration.Carrier.Macro.SamplingOperator

/-! # Approximate operators with a uniform modulus by finite samples -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {X E : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem by_precision {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {T : E →L[ℂ] F}
    (h : ∀ ε : ℝ, 0 < ε → ∃ A, Approximable A ∧ ‖T-A‖ ≤ ε) : Approximable T := by
  intro S c u
  apply c.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε p
  obtain ⟨A,r,w⟩ := h (ε/2) (half_pos p)
  exact ⟨A,r S c u,by rw [dist_eq_norm]; exact w.trans_lt (half_lt_self p)⟩

theorem sample_approx {T : E →L[ℂ] C(X,ℂ)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x t i, dist t i < δ →
      ‖T x t - T x i‖ ≤ ε*‖x‖) : Approximable T := by
  apply by_precision
  intro ε p
  obtain ⟨δ,q,v⟩ := h ε p
  obtain ⟨s,w,a,b,c⟩ := hats (X:=X) q
  refine ⟨∑ i ∈ s, sample T w i,approximable_sum s (fun _ => rank_one _ _),?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ p.le
  intro x
  apply (ContinuousMap.norm_le _ (mul_nonneg p.le (norm_nonneg x))).mpr
  intro t
  rw [sub_apply,ContinuousMap.sub_apply,sample_eq]
  exact average_bound a b c (v x) t

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.sample_approx
