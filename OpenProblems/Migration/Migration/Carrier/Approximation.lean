import Migration.Carrier.CellMean

/-! # Replacing a rapidly oscillating reference in a continuous integral -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {E : Type} [PseudoMetricSpace E] {A B : ℕ → ℝ → E}

def Close {E : Type} [PseudoMetricSpace E] (A B : ℕ → ℝ → E) :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ cell, dist (B n s) (A n s) < ε

theorem Close.map {F : Type} [PseudoMetricSpace F] {K : Set E} (h : Close A B)
    (p : IsCompact K) (u : ∀ n s, s ∈ cell → B n s ∈ K)
    {g : E → F} (c : ∀ z ∈ K, ContinuousAt g z) :
    Close (fun n s => g (A n s)) (fun n s => g (B n s)) := by
  intro ε e
  have a := p.uniformContinuousAt_of_continuousAt g c
    (Metric.uniformity_basis_dist.mem_of_mem e)
  obtain ⟨δ,b,r⟩ := Metric.mem_uniformity_dist.mp a
  filter_upwards [h δ b] with n d s j
  exact r (d s j) (u n s j)

theorem Close.integral {U V : ℕ → ℝ → ℝ} {a : ℝ} (h : Close U V)
    (c : ∀ᶠ n in atTop, ContinuousOn (U n) cell) (d : ∀ n, Continuous (V n))
    (v : Tendsto (fun n => prim (V n) (2*π)) atTop (𝓝 a)) :
    Tendsto (fun n => prim (U n) (2*π)) atTop (𝓝 a) := by
  have y : Tendsto (fun n => prim (U n) (2*π) - prim (V n) (2*π)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have l := period_pos
    filter_upwards [c,h (ε/2/(2*π)) (by positivity)] with n b r
    rw [Real.dist_eq,sub_zero]
    unfold prim
    rw [← intervalIntegral.integral_sub (b.intervalIntegrable_of_Icc l.le)
      ((d n).intervalIntegrable _ _)]
    rw [← Real.norm_eq_abs]
    apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε/2/(2*π)) ?_)
    · rw [sub_zero,abs_of_pos l,div_mul_cancel₀ _ l.ne']; exact half_lt_self e
    intro s j
    rw [uIoc_of_le l.le] at j
    have w := r s (Ioc_subset_Icc_self j)
    rw [dist_comm,Real.dist_eq] at w
    rw [Real.norm_eq_abs]; exact w.le
  simpa only [sub_add_cancel,zero_add] using y.add v

end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.Close.map
#print axioms MigrationGeometry.Carrier.Repeat.Close.integral
