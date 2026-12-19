import SolitonClassification.Limits.ActualReflection

/-! # At high stress the two-inflection exception is necessarily a pure dilation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem short_reversal :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots →
      Nonempty p.slow.Chart ∧
      ∀ g : p.slow.Chart, Phased.path p g=Phased.mirror (Phased.path p g) := by
  apply by_large_sequence
  intro p h f
  obtain ⟨φ,i,Y,W,a⟩ := Profile.compact h
  have j (n : ℕ) : (p (φ n)).TwoRoots := by
    by_contra b
    exact f (φ n) fun u => (b u).elim
  have d (n : ℕ) (k : Nonempty (p (φ n)).slow.Chart) :
      ∃ g : (p (φ n)).slow.Chart,
        Phased.path (p (φ n)) g≠Phased.mirror (Phased.path (p (φ n)) g) :=
    not_forall.mp (fun z => f (φ n) fun _ => ⟨k,z⟩)
  obtain ⟨ψ,s,c⟩ := extraction_of_frequently_atTop (a.two_charts j).frequently
  choose g b using fun n => d _ (c n)
  obtain ⟨n,l⟩ := ((a.extract s).single_symmetric (fun n => j _) g).exists
  exact b n l

theorem short_is_pure :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots → p.b=0 ∧
      ∀ g : p.slow.Chart, p.along (g.time 0)=0 := by
  obtain ⟨R,i⟩ := short_reversal
  refine ⟨R,fun p h j => ?_⟩
  obtain ⟨⟨g⟩,k⟩ := i p h j
  exact ⟨(Phased.pitch_zero (k g)).1,fun g => (Phased.pitch_zero (k g)).2⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.short_reversal
#print axioms ClosedSimilarity.Limits.short_is_pure
