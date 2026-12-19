import SolitonClassification.Limits.ShortIsPure
import SolitonClassification.Limits.TurnQuantization

/-! # Bounds for all nonzero pitches, including pitches tending arbitrarily fast to zero -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem mixed_long :
    ∃ R, ∀ p : Profile, R≤p.H → p.b≠0 → ¬p.TwoRoots := by
  obtain ⟨R,i⟩ := short_is_pure
  exact ⟨R,fun p h j k => j (i p h k).1⟩

theorem mixed_floor {ε : ℝ} (i : 0<ε) :
    ∃ R, ∀ p : Profile, R≤p.H → p.b≠0 →
      ∀ u, p.SupportLap u → p.HalfBound u ε := by
  obtain ⟨R,j⟩ := mixed_long
  obtain ⟨S,k⟩ := support_floor i
  exact ⟨max R S,fun p h b => k p (le_of_max_le_right h) (j p (le_of_max_le_left h) b)⟩

theorem mixed_turn {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → p.b≠0 → δ≤p.minimumStress →
      ∀ u, p.SupportLap u → (u≤B ∨ |p.totalTurn u|≤B) →
        ∃ k : ℕ, 1≤k ∧ |(|p.totalTurn u|)-k*π|<ε := by
  obtain ⟨R,j⟩ := mixed_long
  obtain ⟨S,k⟩ := half_turn_law d i B
  exact ⟨max R S,fun p h b v =>
    k p (le_of_max_le_right h) v (j p (le_of_max_le_left h) b)⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.mixed_floor
#print axioms ClosedSimilarity.Limits.mixed_turn
