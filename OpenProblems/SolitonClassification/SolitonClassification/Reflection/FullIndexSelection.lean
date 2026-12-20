import SolitonClassification.Reflection.NearbyClosure

/-! # Selecting approximate nearest points without passing to a subsequence -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Axes

theorem full_index {a : ℝ} {G : ℕ → Set ℝ}
    (h : ∀ r : ℝ, 0<r → ∀ᶠ j in atTop, ∃ t∈G j, dist a t<r) :
    ∃ u : Data ℝ, u ⊤=a ∧ ∀ᶠ j : ℕ in atTop, u j∈G j := by
  classical
  have k (j : ℕ) : ∃ t : ℝ, (G j).Nonempty →
      t∈G j ∧ dist a t<Metric.infDist a (G j)+1/(j+1:ℝ) := by
    by_cases v : (G j).Nonempty
    · obtain ⟨x,f,g⟩ := (Metric.infDist_lt_iff v).mp
        (show Metric.infDist a (G j)<Metric.infDist a (G j)+1/(j+1:ℝ) by
          exact lt_add_of_pos_right _ (by positivity))
      exact ⟨x,fun _ => ⟨f,g⟩⟩
    exact ⟨a,fun e => (v e).elim⟩
  choose u p using k
  have v : Tendsto u atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro r b
    have w := _root_.half_pos b
    filter_upwards [h _ w,(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
      (gt_mem_nhds w)] with j y z
    obtain ⟨x,m,n⟩ := y
    have c := (Metric.infDist_le_dist_of_mem (x:=a) m).trans_lt n
    rw [dist_comm]
    change 1/(j+1:ℝ)<r/2 at z
    linarith only [c,z,(p j ⟨x,m⟩).2]
  let f : Data ℝ := ⟨ENat.recTopCoe a u,continuous_index (by
    simpa only [ENat.recTopCoe_natCast,ENat.recTopCoe_top] using! v)⟩
  refine ⟨f,rfl,?_⟩
  filter_upwards [h 1 one_pos] with j y
  obtain ⟨x,m,_⟩ := y
  exact (p j ⟨x,m⟩).1

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.full_index
