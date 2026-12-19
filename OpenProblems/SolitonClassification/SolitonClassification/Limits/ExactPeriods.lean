import SolitonClassification.Limits.PeriodAccuracy

/-! # Exact inflection multiplicity and a uniform phase estimate in arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- A count and a rate holding for every choice of the starting point.
The half-open convention includes the initial endpoint and omits the final one. -/
theorem exact_period_counts {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress →
      (∀ x, p.c.k x=0 → p.c.v x≠0) ∧
      ∀ u, p.SupportLap u → ∃ k : ℕ, 1≤k ∧
        (∀ Z, crossings p.c.k ⊆ Z → Z ⊆ {x|p.c.k x=0} → ∀ x,
          (Ico x (x+p.A*u) ∩ Z).Finite ∧ (Ico x (x+p.A*u) ∩ Z).ncard=2*k) ∧
        ∀ x, |(2:ℝ)*k/p.H-p.arcFrequency x (x+u)|≤phasePrice δ*u/(cycle*p.H^2) := by
  obtain ⟨R,j⟩ := high_chart d
  refine ⟨R,fun p i h => ?_⟩
  obtain ⟨a⟩ := j _ i h
  refine ⟨p.simple_zeros a,fun u m => ?_⟩
  obtain ⟨k,r⟩ := p.runs m a
  refine ⟨k,r.positive,fun _ => r.anywhere,fun x => ?_⟩
  rw [←r.changes x]
  exact r.count_control d h x

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.exact_period_counts
