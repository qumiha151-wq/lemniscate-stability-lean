import Migration.Carrier.PeriodMesh

/-! # Quantitative oscillatory averaging for an arbitrary continuous weight -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {w f g : ℝ → ℝ} {n i : ℕ} {m B ε a b : ℝ}

theorem whole_bound (p : 0 < n) (q : Function.Periodic w (2*π))
    (z : prim w (2*π) = 0) (c : Continuous w) (d : Continuous f)
    (r : ∀ s, |w s| ≤ B)
    (u : ∀ s ∈ cell, ∀ t ∈ cell, |s-t| ≤ size n → |f s - f t| ≤ ε) :
    |∫ x in (0:ℝ)..2*π, w ((n:ℝ)*x) * f x| ≤ B*ε*(2*π) := by
  let G (s : ℝ) := w ((n:ℝ)*s) * f s
  have cg : Continuous G := (c.comp (continuous_const.mul continuous_id)).mul d
  have v := intervalIntegral.sum_integral_adjacent_intervals (a := point n) (n := n)
    (fun _ _ => cg.intervalIntegrable (μ := volume) _ _)
  rw [start,finish p] at v
  change |∫ x in (0:ℝ)..2*π, G x| ≤ _
  rw [← v]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have e : ∑ _i ∈ Finset.range n, B*ε*size n = B*ε*(2*π) := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm]
    exact congrArg (fun x => B*ε*x) (finish p)
  rw [← e]
  apply Finset.sum_le_sum
  intro i j
  obtain ⟨a,b,k⟩ := mesh p (Finset.mem_range.mp j)
  rw [k] at b ⊢
  apply part_bound p q z c d r
  intro x h
  apply u x ⟨a.trans h.1,h.2.trans b⟩ _ ⟨a,by linarith [h.1,h.2]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith [h.2]

theorem zero_mean (q : Function.Periodic w (2*π))
    (z : prim w (2*π) = 0) (c : Continuous w) (d : Continuous f) :
    Tendsto (fun n : ℕ => ∫ x in (0:ℝ)..2*π, w ((n:ℝ)*x) * f x) atTop (𝓝 0) := by
  obtain ⟨B,b,r⟩ := coefficient c (2*π)
  have a (s : ℝ) : |w s| ≤ B := by
    obtain ⟨u,v,e⟩ := q.exists_mem_Ico period_pos s 0
    rw [zero_add] at v
    rw [e]; exact r _ (Ico_subset_Icc_self v)
  apply Metric.tendsto_nhds.mpr
  intro ε j
  let η := ε/(2*B*(2*π))
  obtain ⟨δ,p,y⟩ := Metric.uniformContinuousOn_iff.mp
    (cell_compact.uniformContinuousOn_of_continuous d.continuousOn) η (by unfold η; positivity)
  filter_upwards [eventually_gt_atTop 0,(tendsto_const_div_atTop_nhds_zero_nat (2*π)).eventually
    (gt_mem_nhds p)] with n l h
  rw [Real.dist_eq,sub_zero]
  have i : B*η*(2*π) < ε := by unfold η; field_simp; linarith
  apply lt_of_le_of_lt (whole_bound l q z c d a _) i
  intro s u t v e
  rw [← Real.dist_eq] at e ⊢
  exact (y s u t v (e.trans_lt h)).le

end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.whole_bound
#print axioms MigrationGeometry.Carrier.Repeat.zero_mean
