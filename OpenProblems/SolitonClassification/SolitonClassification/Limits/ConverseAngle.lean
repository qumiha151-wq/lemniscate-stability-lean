import SolitonClassification.Limits.NearSection

/-! # Only small nonzero rational angles occur for high-stress two-inflection returns -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem rational_converse {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots →
      ∃ (t : ℝ) (n : ℕ) (m : ℤ), Returns p t ∧ t≠0 ∧ |t|<δ ∧
        0<n ∧ n*t=m*(2*π) ∧ p.rotation=m*(2*π) ∧
        ∀ s, (Ico s (s+p.c.period) ∩ crossings p.c.k).ncard=2*n := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := two_signs
  obtain ⟨R,a⟩ := covers_both f g
  obtain ⟨S,i⟩ := f.small d
  obtain ⟨T,j⟩ := g.small d
  obtain ⟨U,k⟩ := short_reversal
  refine ⟨max R (max S (max T U)),fun p h b => ?_⟩
  simp only [max_le_iff] at h
  obtain ⟨t,w⟩ := (returns_iff p).mpr b
  obtain ⟨z⟩ := (k p h.2.2.2 b).1
  obtain ⟨n,m,o⟩ := w.rational z
  refine ⟨t,n,m,w,?_,?_,o⟩
  · rcases a p h.1 t w with ⟨v,_,_⟩|⟨v,_,_⟩
    · exact left_ne_zero_of_mul v.ne
    exact left_ne_zero_of_mul v.ne'
  rcases a p h.1 t w with ⟨_,_,v⟩|⟨_,_,v⟩
  · exact i _ h.2.1 v t w
  exact j _ h.2.2.1 v t w

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.rational_converse
