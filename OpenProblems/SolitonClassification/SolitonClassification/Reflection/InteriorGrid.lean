import SolitonClassification.Reflection.OddTurnGrid

/-! # Hitting an open scaled interval without a transversality assumption -/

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

theorem dense_grid {x y : ℝ} (e : x<y) {f g : ℕ → ℝ}
    (h : Tendsto f atTop (𝓝 x)) (k : Tendsto g atTop (𝓝 y)) :
    ∀ᶠ j in atTop, ∃ d : ℝ, d∈Icc (f j) (g j) ∧
      ∃ m n : ℕ, j≤n ∧ OddTurn (π*(1+d/(j:ℝ)^2)) m n := by
  obtain ⟨u,v,w⟩ := exists_between e
  obtain ⟨d,r,s,t⟩ : ∃ d : ℝ, x<d ∧ d<y ∧ d≠0 := by
    by_cases i : u=0
    · obtain ⟨a,b,c⟩ := exists_between w
      exact ⟨a,v.trans b,c,(i ▸ b : 0<a).ne'⟩
    exact ⟨u,v,w,i⟩
  rcases lt_or_gt_of_ne t with l|l
  · have z := rational_limit l
    filter_upwards [h.eventually_lt z r,z.eventually_lt k s,odd_grid l] with j a b c
    exact ⟨_,⟨a.le,b.le⟩,_,_,c.1,c.2.1⟩
  have p := neg_lt_zero.mpr l
  have z := (rational_limit p).neg
  rw [neg_neg] at z
  filter_upwards [h.eventually_lt z r,z.eventually_lt k s,odd_grid p] with j a b c
  exact ⟨_,⟨a.le,b.le⟩,_,_,c.1,c.2.2⟩

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.dense_grid
