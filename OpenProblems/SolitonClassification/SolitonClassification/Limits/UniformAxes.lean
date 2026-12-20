import SolitonClassification.Limits.SelectedRatio

/-! # A uniform axis law on the complement of the two-inflection family -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem long_axes {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → ¬p.TwoRoots → ∀ u, Returns δ B p u → HalfReturn p u →
      |p.minimumStress-target^2|<ε := by
  apply by_large_sequence
  intro p h f
  push Not at f
  choose u m r b using fun n => (f n).2
  obtain ⟨φ,Y,W,L,_,a,l,e,_⟩ := Returns.compact m d h
  have k (n : ℕ) := (m (φ n)).lap
  have v := a.minimum_support_limit e l k
  rw [a.selected_ratio e l k (fun _ => r _) (fun _ => (f _).1)] at v
  obtain ⟨n,z⟩ := (difference_small i v tendsto_const_nhds).exists
  exact (b (φ n)).not_gt z

theorem short_axes {ε : ℝ} (i : 0<ε) :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots → |p.minimumStress-1|<ε := by
  apply by_large_sequence
  intro p h f
  push Not at f
  obtain ⟨_,_,_,m⟩ := two_collapse h (fun n => (f n).1)
  obtain ⟨n,z⟩ := (difference_small i m tendsto_const_nhds).exists
  exact (f n).2.not_gt z

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.long_axes
#print axioms ClosedSimilarity.Limits.Selected.short_axes
