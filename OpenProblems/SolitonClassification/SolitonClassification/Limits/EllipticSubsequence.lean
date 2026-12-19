import SolitonClassification.Limits.EmbeddedLimit
import SolitonClassification.Limits.StrongInflections
import SolitonClassification.Limits.EllipticCost

/-! # Compactness for a bounded sequence of positive-stress periods -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem elliptic_subsequence {p : ℕ → Profile} {δ : ℝ} (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop) (v : ∀ n x, δ≤(p n).slow.w x)
    (b : ∃ K, ∀ᶠ n in atTop, (p n).length≤K) :
    ∃ (φ : ℕ → ℕ) (Y W : ℝ → ℂ) (L : ℝ), StrictMono φ ∧
      Convergence (fun n => (p (φ n)).slow) Y W ∧
      Tendsto (fun n => (p (φ n)).length) atTop (𝓝 L) ∧
      Ellipse Y W ∧ δ≤ratio Y^2 := by
  obtain ⟨K,m⟩ := b
  obtain ⟨L,_,u,i,l⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=K)).tendsto_subseq'
    (x:=fun n => (p n).length) (m.mono fun n k => ⟨(p n).length_pos.le,k⟩).frequently
  obtain ⟨ψ,j,Y,W,a⟩ := Profile.compact (p:=p ∘ u) (h.comp i.tendsto_atTop)
  exact ⟨u ∘ ψ,Y,W,L,i.comp j,a,l.comp j.tendsto_atTop,
    a.positive_ellipse d (fun n => v _)⟩

theorem obstructed_turns {p : ℕ → Profile} {Y W : ℝ → ℂ} {L : ℝ} {q : ℕ}
    (a : Convergence (fun n => (p n).slow) Y W)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    (e : Ellipse Y W) (m : EllipseMoments Y W L q) (b : ∀ n, ¬(p n).Simple) :
    2≤(q:ℝ) := by
  have i := m.positive
  have r : q≠1 := by
    intro h
    have k := m.turns
    rw [h,Nat.cast_one,one_mul] at k
    obtain ⟨n,f⟩ := (a.simple_eventually l e k).exists
    exact b n f
  exact_mod_cast (show 2≤q by omega)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.elliptic_subsequence
#print axioms ClosedSimilarity.Limits.obstructed_turns
