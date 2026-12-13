import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric

/-- A smooth map into an arbitrary neighbourhood that leaves a smaller
neighbourhood unchanged. -/
theorem local_cutoff {s : ℝ} {J : Set ℝ} (hj : J ∈ 𝓝 s) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, φ x ∈ J) ∧ φ =ᶠ[𝓝 s] id := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hj
  let b : ContDiffBump s := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => b x * (x-s) + s,
    (b.contDiff.mul (contDiff_id.sub contDiff_const)).add contDiff_const,?_,?_⟩
  · intro x
    apply sub
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_right,abs_mul,abs_of_nonneg b.nonneg]
    rcases lt_or_ge (dist x s) r with near|far
    · rw [Real.dist_eq] at near
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt near
    · rw [b.zero_of_le_dist far,zero_mul]
      exact hr
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp only [hx,Pi.one_apply,one_mul,sub_add_cancel,id_eq]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.local_cutoff
