import SolitonClassification.Reflection.InteriorRatios

/-! # Limits in physical normalization on a single full sequence -/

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

namespace Laps
variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem rational : ∀ᶠ j in atTop, RationalTurn (P j).turn (M j) (N j) :=
  s.closed.mono fun _ p => p.choose

theorem peak : Tendsto (fun j => (X j).H) atTop atTop := by
  refine tendsto_atTop.2 (fun B => ?_)
  filter_upwards [s.closed,s.toSequence.high B] with j k y
  obtain ⟨h,u⟩ := k
  rw [u];exact (y h).1.le

theorem stress : Tendsto (fun j => (X j).minimumStress) atTop (𝓝 (a^2)) := by
  apply Metric.tendsto_nhds.mpr
  intro r b
  filter_upwards [s.closed,s.toSequence.measured_limit b] with j k y
  obtain ⟨h,u⟩ := k
  rw [Real.dist_eq,u];exact y h

theorem first_nonshort : ∀ᶠ j in atTop,
    FirstReturn (X j) j (M j) (N j) ∧ ¬(X j).TwoRoots := by
  filter_upwards [s.closed,s.toSequence.first,eventually_gt_atTop 1] with j k y v
  obtain ⟨h,u⟩ := k
  rw [u];exact ⟨y h,(y h).nonshort v⟩

theorem actual : ∀ᶠ j in atTop, shift P j=(j:ℝ)^2*(2*(M j:ℝ)/N j-1) := by
  filter_upwards [s.rational] with j h
  have := h.2.1
  rw [shift,h.2.2.2]
  field_simp

end Laps

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.Laps.rational
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.Laps.peak
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.Laps.stress
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.Laps.first_nonshort
