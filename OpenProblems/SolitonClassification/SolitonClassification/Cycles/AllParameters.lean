import SolitonClassification.Cycles.LapLimit

/-! # Uniform approximation for all real arclength parameters -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
theorem global_laps {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ}
    (h : TendstoLocallyUniformly F G atTop) (j : ∀ n, Function.Periodic (F n) 1) :
    Function.Periodic G 1 ∧ TendstoUniformly F G atTop := by
  have a (x : ℝ) := ((tendstoLocallyUniformly_iff_forall_isCompact.mp h) {x}
    isCompact_singleton).tendsto_at (mem_singleton x)
  have c : Function.Periodic G 1 := by
    intro x
    apply tendsto_nhds_unique (a (x+1))
    exact (a x).congr (fun n => (j n x).symm)
  refine ⟨c,Metric.tendstoUniformly_iff.mpr fun ε u => ?_⟩
  have y := (tendstoLocallyUniformly_iff_forall_isCompact.mp h) (Icc 0 1) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp y ε u] with n b x
  have d : Function.Periodic (fun t => dist (G t) (F n t)) 1 := by
    intro t
    dsimp
    rw [c t,j n t]
  obtain ⟨t,v,w⟩ := d.exists_mem_Ico₀ one_pos x
  exact w.trans_lt (b _ (Ico_subset_Icc_self v))

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.global_laps
