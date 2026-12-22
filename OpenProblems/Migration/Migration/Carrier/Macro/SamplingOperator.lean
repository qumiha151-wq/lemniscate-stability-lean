import Migration.Carrier.Macro.SamplingWeights

/-! # Finite linear interpolation with an explicit uniform error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {X E : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [CompactSpace X] in
theorem average_bound {δ ε : ℝ} {s : Finset X} {w : X → C(X,ℝ)}
    (p : ∀ i t, 0 ≤ w i t) (u : ∀ t, ∑ i ∈ s, w i t = 1)
    (r : ∀ i t, 0 < w i t → dist t i < δ) {f : C(X,ℂ)}
    (h : ∀ t i, dist t i < δ → ‖f t - f i‖ ≤ ε) (t : X) :
    ‖f t - ∑ i ∈ s, f i * (w i t : ℂ)‖ ≤ ε := by
  have y : ∑ i ∈ s, (w i t:ℂ) = 1 := by exact_mod_cast u t
  rw [show f t - ∑ i ∈ s, f i * (w i t:ℂ) =
      ∑ i ∈ s, (f t - f i) * (w i t:ℂ) by
        simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,y,mul_one]]
  apply (norm_sum_le ..).trans
  have e : ∑ i ∈ s, ε * w i t = ε := by rw [← Finset.mul_sum,u,mul_one]
  refine le_trans ?_ e.le
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (p i t)]
  rcases (p i t).eq_or_lt with b|b
  · rw [← b,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (h t i (r i t b)) b.le

def sample (T : E →L[ℂ] C(X,ℂ)) (w : X → C(X,ℝ)) (i : X) :=
  ((ContinuousMap.evalCLM ℂ i).comp T).smulRight
    (⟨fun t => (w i t:ℂ),Complex.continuous_ofReal.comp (w i).continuous⟩ : C(X,ℂ))

theorem sample_eq (T : E →L[ℂ] C(X,ℂ)) (w : X → C(X,ℝ)) (s : Finset X) (x : E) (t : X) :
    (∑ i ∈ s, sample T w i) x t = ∑ i ∈ s, T x i * (w i t:ℂ) := by
  rw [sum_apply,ContinuousMap.sum_apply]
  rfl

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.average_bound
#print axioms MigrationGeometry.Carrier.Macro.sample_eq
