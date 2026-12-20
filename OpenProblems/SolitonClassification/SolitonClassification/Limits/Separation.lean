import SolitonClassification.Limits.UniformAxes

/-! # One observable separates the branches, with no imposed lower stress cutoff -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def threshold : ℝ := (1+target^2)/2

theorem threshold_bounds : threshold∈Ioo (target^2) 1 := by
  obtain ⟨i,j⟩ := target_bounds
  unfold threshold
  constructor <;> nlinarith

theorem no_cutoff {ε : ℝ} (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → ¬p.TwoRoots → ∀ u, p.SupportLap u → HalfReturn p u →
      (u≤B ∨ |p.totalTurn u|≤B) →
      p.minimumStress<ε ∨ |p.minimumStress-target^2|<ε := by
  obtain ⟨R,h⟩ := long_axes i i B
  refine ⟨R,fun p a b u l j m => ?_⟩
  exact or_iff_not_imp_left.mpr fun v => h p a b u ⟨le_of_not_gt v,l,m⟩ j

theorem separation (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → ∀ u, p.SupportLap u → HalfReturn p u →
      (u≤B ∨ |p.totalTurn u|≤B) →
      (p.TwoRoots → threshold<p.minimumStress) ∧
      (¬p.TwoRoots → p.minimumStress<threshold) := by
  obtain ⟨s,h⟩ := short_axes (sub_pos.mpr threshold_bounds.2)
  obtain ⟨t,k⟩ := no_cutoff (sub_pos.mpr threshold_bounds.1) B
  refine ⟨max s t,fun p a u l j m => ⟨fun b => ?_,fun b => ?_⟩⟩
  · linarith only [(abs_lt.mp (h p ((le_max_left ..).trans a) b)).1]
  rcases k p ((le_max_right ..).trans a) b u l j m with v|v
  · linarith only [v,sq_nonneg target]
  linarith only [(abs_lt.mp v).2]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.threshold_bounds
#print axioms ClosedSimilarity.Limits.Selected.no_cutoff
#print axioms ClosedSimilarity.Limits.Selected.separation
