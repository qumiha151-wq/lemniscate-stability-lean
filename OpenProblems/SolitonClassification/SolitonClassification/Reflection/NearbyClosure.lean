import SolitonClassification.Reflection.LocalVariation

/-! # Exact rational closures in every neighbourhood for every sufficiently large index -/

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

def candidates (Z : Pieces) (j : ℕ) : Set ℝ :=
  {t | ∃ m n : ℕ, j≤n ∧ OddTurn (rotation (slice (Z t) j)) m n}

theorem nearby {a : ℝ} {g A : Heights} {Z : Pieces} {N : ℕ}
    (p : ∀ᶠ t in 𝓝 a, Turning g Z A N t) {r : ℝ} (w : 0<r) :
    ∀ᶠ j in atTop, ∃ t∈candidates Z j, dist a t<r := by
  have e : ∀ᶠ t in 𝓝 a, Turning g Z A N t ∧ t∈Metric.ball a r :=
    p.and (Metric.ball_mem_nhds a w)
  obtain ⟨l,u,i,v⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
  obtain ⟨x,h,y,k,c⟩ := varies i (fun _ f => (v f).1.arcs.ratio)
  filter_upwards [dense_grid c (value_limit (v h).1) (value_limit (v k).1),
    eventually_ge_atTop N,eventually_gt_atTop 0] with j b o a₀
  obtain ⟨d,s,m,n,t,z⟩ := b
  have f : ContinuousOn (fun t => A t j) (Ioo l u) :=
    fun _ q => ((v q).1.smooth.continuousAt.eval_const _).continuousWithinAt
  obtain ⟨t₀,i₀,w₀⟩ := isPreconnected_Ioo.intermediate_value h k f s
  refine ⟨t₀,⟨m,n,t,?_⟩,?_⟩
  · rw [rotated (v i₀).1 o a₀,show A t₀ j=d from w₀]
    exact z
  rw [dist_comm]
  exact (v i₀).2

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.nearby
