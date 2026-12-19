import SolitonClassification.Limits.SaturatedChord

/-! # A uniform asymptotic lower bound for every closed period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem by_large_sequence {P : Profile → Prop}
    (h : ∀ p : ℕ → Profile, Tendsto (fun n => (p n).H) atTop atTop →
      (∀ n, ¬P (p n)) → False) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → P p := by
  by_contra! k
  choose p g q using fun n : ℕ => k (n:ℝ)
  exact h p (tendsto_atTop_mono g tendsto_natCast_atTop_atTop) q

theorem closed_subsequence {p : ℕ → Profile} {b : ℝ}
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (k : ∀ n, (p n).length≤b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L ≤ b, ∃ Y W,
      Tendsto (fun n => (p (φ n)).length) atTop (𝓝 L) ∧
      Convergence (fun n => (p (φ n)).slow) Y W ∧ ClosedTrace Y W L := by
  obtain ⟨L,i,ψ,m,w⟩ := isCompact_Icc.tendsto_subseq (x:=fun n => (p n).length)
    (fun n => ⟨(p n).length_pos.le,k n⟩)
  obtain ⟨φ,v,Y,W,g⟩ := Profile.compact (p:=p ∘ ψ) (h.comp m.tendsto_atTop)
  have j := w.comp v.tendsto_atTop
  exact ⟨ψ ∘ φ,m.comp v,L,i.2,Y,W,j,g,Profile.closed_trace g j⟩

/-- Uniform liminf for the physical closed length divided by sqrt(max stress).
The epsilon formulation also covers sequences escaping to positive infinity. -/
theorem lower_length {b : ℝ} (hb : b<minLength) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → b<p.length := by
  apply by_large_sequence
  intro p h k
  obtain ⟨_,_,_,i,_,_,_,_,g⟩ := closed_subsequence h (fun n => le_of_not_gt (k n))
  exact hb.not_ge (g.length.trans i)

theorem shortest_limit {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W)
    (h : Tendsto (fun n => (p n).length) atTop (𝓝 minLength)) :
    Straight Y W ∧ recovery Y W :=
  (Profile.closed_trace a h).equality rfl

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.lower_length
#print axioms ClosedSimilarity.Limits.shortest_limit
