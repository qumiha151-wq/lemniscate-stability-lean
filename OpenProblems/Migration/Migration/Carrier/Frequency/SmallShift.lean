import Migration.Carrier.Frequency.QuarticShift

/-! # The total preconditioned perturbation can be made arbitrarily small -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}
variable {L : ℝ}

theorem loss_limit (ξ : ℝ) (n : ℤ) : Tendsto (fun L => weightLoss ξ L n) atTop (𝓝 0) := by
  have t := tendsto_atTop_add_const_right (atTop : Filter ℝ) (freq ξ n ^ 4) tendsto_id
  simpa only [weightLoss,invDiag,Pi.inv_apply,id_eq,zero_mul] using
    t.inv_tendsto_atTop.mul_const ((1+freq ξ n)^2)

theorem loss_finite (ξ : ℝ) (s : Finset ℤ) :
    Tendsto (fun L => ∑ n ∈ s, weightLoss ξ L n) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (f := fun n L => weightLoss ξ L n)
    (a := fun _ => 0) s (fun n _ => loss_limit ξ n)

theorem loss_small (h : |ξ| ≤ 1) {ε : ℝ} (p : 0 < ε) :
    ∃ L, 1 ≤ L ∧ ∑' n, weightLoss ξ L n < ε := by
  let K := fun n => 32 * kernel n
  have s : Summable K := kernel_sum.mul_left 32
  obtain ⟨t,j⟩ := (s.hasSum.eventually (lt_mem_nhds (show (∑' n, K n) - ε/2 <
    ∑' n, K n by linarith))).exists
  obtain ⟨L,l,y⟩ := ((eventually_ge_atTop (1:ℝ)).and ((loss_finite ξ t).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/2 by linarith)))).exists
  have a := loss_sum h l
  have k := (a.subtype (fun n => n ∉ t)).tsum_le_tsum (fun n : { n // n ∉ t } => loss_bound h l n.val)
    (s.subtype (fun n => n ∉ t))
  refine ⟨L,l,?_⟩
  rw [← a.sum_add_tsum_subtype_compl t]
  change (∑' n, K n) - ε/2 < ∑ n ∈ t, K n at j
  change ∑ n ∈ t, weightLoss ξ L n < ε/2 at y
  linarith only [s.sum_add_tsum_subtype_compl t,j,y,k]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.loss_small
