import SolitonClassification.Limits.SupportPrediction
import SolitonClassification.Limits.TurnRate
import SolitonClassification.Limits.PositiveStress

/-! # Uniform elliptic laws for non-closed support cycles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem support_subsequence {p : ℕ → Profile} {δ : ℝ} {u : ℕ → ℝ} (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop) (v : ∀ n x, δ≤(p n).slow.w x)
    (r : ∀ n, (p n).SupportLap (u n)) (b : ∃ K, ∀ᶠ n in atTop, u n≤K) :
    ∃ (φ : ℕ → ℕ) (Y W : ℝ → ℂ) (L : ℝ), StrictMono φ ∧
      Convergence (fun n => (p (φ n)).slow) Y W ∧
      Tendsto (u ∘ φ) atTop (𝓝 L) ∧ Ellipse Y W ∧ δ≤ratio Y^2 := by
  obtain ⟨K,m⟩ := b
  obtain ⟨L,_,s,i,l⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=K)).tendsto_subseq'
    (x:=u) (m.mono fun n k => ⟨(r n).positive.le,k⟩).frequently
  obtain ⟨ψ,j,Y,W,a⟩ := Profile.compact (p:=p ∘ s) (h.comp i.tendsto_atTop)
  exact ⟨s ∘ ψ,Y,W,L,i.comp j,a,l.comp j.tendsto_atTop,
    a.positive_ellipse d (fun n => v _)⟩

/-- No lower bound on the slow return time. Either a length bound or
an angular bound suffices. Arbitrary short circular limits are included. -/
theorem support_law {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress →
      ∀ u, p.SupportLap u → (u≤B ∨ |p.totalTurn u|≤B) → p.SupportMatch u ε := by
  apply by_large_sequence
  intro p h f
  push Not at f
  have v (n : ℕ) (t : ℝ) : δ≤(p n).slow.w t := by
    obtain ⟨_,_,_,g⟩ := (p n).least_stress
    exact (f n).1.trans (g t)
  choose u k m b using fun n => (f n).2
  obtain ⟨c,R,j,r⟩ := per_turn_rate d
  have t : ∀ᶠ n in atTop, u n≤max B (B/c) := by
    filter_upwards [h.eventually (eventually_ge_atTop R)] with n w
    rcases m n with s|s
    · exact le_max_of_le_left s
    apply le_max_of_le_right
    rw [le_div_iff₀ j,mul_comm]
    exact (r _ w (v n) _ (k n)).trans s
  obtain ⟨φ,Y,W,L,_,a,l,e,_⟩ := support_subsequence d h v k ⟨_,t⟩
  obtain ⟨n,z⟩ := (a.support_match e l (fun n => k _) (fun n x => d.trans_le (v _ _)) i).exists
  exact b (φ n) z

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.support_law
