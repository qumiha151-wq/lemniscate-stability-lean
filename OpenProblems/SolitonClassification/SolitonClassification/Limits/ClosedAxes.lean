import SolitonClassification.Limits.Separation

/-! # The threshold test on a closed immersion and its consequence for mixed generators -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def Bounded (B : ℝ) (p : Profile) := p.length≤B ∨ |p.rotation|≤B

theorem closed_separation (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → Bounded B p →
      p.minimumStress≠threshold ∧ (p.TwoRoots ↔ threshold<p.minimumStress) ∧
      (threshold<p.minimumStress → p.a=1 ∧ p.b=0) := by
  obtain ⟨s,h⟩ := separation B
  obtain ⟨t,k⟩ := short_rigidity
  refine ⟨max s t,fun p r v => ?_⟩
  have g := h p ((le_max_left ..).trans r) _ p.lap (closed_return p)
    (by rw [full_turn];exact v)
  have j : threshold<p.minimumStress → p.TwoRoots :=
    fun i => by_contra fun b => i.not_gt (g.2 b)
  refine ⟨?_,⟨g.1,j⟩,fun i => ?_⟩
  · by_cases i : p.TwoRoots
    · exact (g.1 i).ne'
    exact (g.2 i).ne
  have m := k p ((le_max_right ..).trans r) (j i)
  exact ⟨m.1,m.2.1⟩

theorem closed_axes {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → Bounded B p → δ≤p.minimumStress →
      (p.TwoRoots → |p.minimumStress-1|<ε) ∧
      (¬p.TwoRoots ∨ p.b≠0 → |p.minimumStress-target^2|<ε) := by
  obtain ⟨s,h⟩ := long_axes d i B
  obtain ⟨t,k⟩ := short_axes i
  obtain ⟨v,g⟩ := short_rigidity
  refine ⟨max (max s t) v,fun p r m b => ?_⟩
  obtain ⟨⟨a,c⟩,w⟩ := (max_le_iff.mp r).imp_left max_le_iff.mp
  refine ⟨k p c,fun j => h p a ?_ _ ⟨b,p.lap,by rw [full_turn];exact m⟩ (closed_return p)⟩
  intro y
  exact j.elim (fun z => z y) (fun z => z (g p w y).2.1)

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.closed_separation
#print axioms ClosedSimilarity.Limits.Selected.closed_axes
