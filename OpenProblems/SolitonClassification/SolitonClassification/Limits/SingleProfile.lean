import SolitonClassification.Limits.ComparableProfiles

/-! # At most two signed traces per large maximum stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Profile.pure_unit {p : Profile} (b : p.b=0) : p.a=1 := by
  rcases p.normalized with e|e
  · rw [b] at e
    nlinarith [p.ap]
  exact e

theorem single_profile :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots →
      ∀ q : Profile, q.TwoRoots → p.H=q.H → 0≤p.across 0*q.across 0 →
        ∀ g : p.slow.Chart, ∀ k : q.slow.Chart, Phased.path p g=Phased.path q k := by
  apply by_large_sequence
  intro p h f
  push Not at f
  choose q j t v g k b using fun n => (f n).2
  have h' : Tendsto (fun n => (q n).H) atTop atTop := h.congr t
  obtain ⟨φ,i,Y,W,a⟩ := Profile.compact h
  obtain ⟨ψ,s,Y',W',a'⟩ := Profile.compact (p:=q ∘ φ) (h'.comp i.tendsto_atTop)
  obtain ⟨R,z⟩ := short_is_pure
  obtain ⟨θ,l,m⟩ := extraction_of_frequently_atTop
    (((a.extract s).high.eventually (eventually_ge_atTop R)).frequently)
  let u := φ ∘ ψ ∘ θ
  have d (n : ℕ) : (p (u n)).a=(q (u n)).a := by
    have c : R≤(p (u n)).H := m n
    rw [Profile.pure_unit (z _ c (f _).1).1,
      Profile.pure_unit (z _ (c.trans_eq (t _)) (j _)).1]
  have w := ((a.extract s).extract l).same_single (a'.extract l)
    (fun n => (f _).1) (fun n => j _) (fun n => g (u n)) (fun n => k (u n))
    (fun n => t _) (fun n => v _) d
  obtain ⟨n,e⟩ := w.exists
  exact b (u n) e

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.single_profile
