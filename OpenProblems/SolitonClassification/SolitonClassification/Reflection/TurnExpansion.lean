import SolitonClassification.Reflection.NormalizedFamily

/-! # The local uniform C¹ expansion of twice the endpoint heading -/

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

def expansion (Z : Pieces) (j : ℕ) (t : ℝ) :=
  (j:ℝ)^2*(2*(slice (Z t) j 1).2.1.2/π-1)

theorem uniform_turn {a : ℝ} {N : ℕ} {g A : Heights} {Z : Pieces}
    (p : ∀ᶠ t in 𝓝 a, Turning g Z A N t) :
    ∃ r : ℝ, 0<r ∧ (∀ t∈Metric.closedBall a r, Turning g Z A N t) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, ∀ t∈Metric.closedBall a r,
        ‖expansion Z j t-angle t‖<ε ∧ ‖deriv (expansion Z j) t-deriv angle t‖<ε := by
  obtain ⟨s,i,k⟩ := uniform_at (p.mono fun _ h => h.smooth) (p.mono fun _ h => h.limit)
  obtain ⟨b,m,w⟩ := Metric.mem_nhds_iff.mp p.eventually_nhds
  let r := min s (b/2)
  have z (t : ℝ) (y : t∈Metric.closedBall a r) : ∀ᶠ u in 𝓝 t, Turning g Z A N u :=
    w (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self m)) y)
  refine ⟨r,lt_min i (by positivity),fun t y => (z t y).self_of_nhds,fun ε h => ?_⟩
  filter_upwards [k ε h,eventually_ge_atTop N] with j l f t e
  have a1 : (fun u => A u j) =ᶠ[𝓝 t] expansion Z j := (z t e).mono fun _ o => o.formula j f
  rw [←a1.eq_of_nhds,←a1.deriv_eq]
  exact l t (Metric.closedBall_subset_closedBall (min_le_left _ _) e)

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.uniform_turn
