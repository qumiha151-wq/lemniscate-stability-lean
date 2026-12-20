import SolitonClassification.Ray.IndexTransfer

/-! # A uniform fourth-power error for both sign-changing and distinct curvature zeros -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem count_error :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ Z : Set ℝ,
      crossings (f.p n).profile.c.k ⊆ Z → Z ⊆ {s|(f.p n).profile.c.k s=0} →
      ((f.p n).periodSet Z).Finite ∧
      |(((f.p n).periodSet Z).ncard:ℝ)-4*(f.p n).n| ≤ K*(f.p n).z.R^4 := by
  obtain ⟨C,d,a⟩ := arc_estimates
  let B := topHeight+1
  let T := diameterLength+1
  let J := C*(1+B*T)+rateCost q/cycle
  have j : topHeight < B := by unfold B; linarith
  have k : diameterLength < T := by unfold T;linarith
  have b : 1 ≤ B := by unfold B; linarith only [top_pos]
  refine ⟨max 1 J,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [f.peak_ratio.eventually (gt_mem_nhds j),
    f.length_limit.eventually (gt_mem_nhds k),f.large_H.eventually (eventually_ge_atTop 1),
    f.scale.eventually (eventually_ge_atTop (initialCost L))] with n y x h v
  intro Z i g
  have e := (div_lt_iff₀ (pow_pos (f.p n).z.pos 6)).mp y
  obtain ⟨p,q⟩ := (f.p n).index_transfer b e.le x.le d.le v
    (a _ h _ _ (f.p n).profile.length_pos.le) i g
  exact ⟨p,q.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem four_indices :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      ((f.p n).periodSet (crossings (f.p n).profile.c.k)).Finite ∧
      |((f.p n).N₀:ℝ)-4*(f.p n).n| ≤ K*(f.p n).z.R^4 := by
  obtain ⟨K,j,h⟩ := f.count_error
  refine ⟨K,j,?_⟩
  filter_upwards [h] with n i
  exact i _ Subset.rfl (fun _ g => g.1)

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.count_error
#print axioms ClosedSimilarity.Limits.Ray.Series.four_indices
