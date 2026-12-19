import SolitonClassification.Limits.WindingLimit
import SolitonClassification.Limits.TurnRate
import SolitonClassification.Limits.EllipticSubsequence

/-! # Embeddedness of all fixed positive-stress profiles of absolute turn below two revolutions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem turn_length_bound {δ B : ℝ} (d : 0<δ) :
    ∃ R K, ∀ p : Profile, R≤p.H → (∀ t, δ≤p.slow.w t) → |p.rotation|≤B → p.length≤K := by
  obtain ⟨c,R,i,k⟩ := rotation_rate d
  refine ⟨R,B/c,fun p j h b => ?_⟩
  rw [le_div_iff₀ i,mul_comm]
  exact (k _ j h).trans b

theorem turn_subsequence {p : ℕ → Profile} {δ B : ℝ} (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop) (v : ∀ n x, δ≤(p n).slow.w x)
    (b : ∀ n, |(p n).rotation|≤B) :
    ∃ (φ : ℕ → ℕ) (Y W : ℝ → ℂ) (L : ℝ), StrictMono φ ∧
      Convergence (fun n => (p (φ n)).slow) Y W ∧
      Tendsto (fun n => (p (φ n)).length) atTop (𝓝 L) ∧
      Ellipse Y W ∧ δ≤ratio Y^2 := by
  obtain ⟨R,K,f⟩ := turn_length_bound (B:=B) d
  exact elliptic_subsequence d h v
    ⟨K,(h.eventually (eventually_ge_atTop R)).mono fun n i => f _ i (v n) (b n)⟩

theorem embedded_by_turn {δ B : ℝ} (d : 0<δ) (k : B<4*π) :
    ∃ R, ∀ p : Profile, R≤p.H → (∀ x, δ≤p.slow.w x) → |p.rotation|≤B → p.Simple := by
  apply by_large_sequence
  intro p h b
  push Not at b
  obtain ⟨φ,Y,W,L,_,a,l,e,_⟩ := turn_subsequence d h (fun n => (b n).1)
    (fun n => (b n).2.1)
  obtain ⟨q,m⟩ := (Profile.closed_trace a l).ellipse_moments e
  have u := obstructed_turns a l e m (fun n => (b (φ n)).2.2)
  obtain ⟨n,w⟩ := (a.circuits l e m).exists
  linarith [mul_le_mul_of_nonneg_right u pi_pos.le,(b (φ n)).2.1]

/-- Absolute turning number one. The conclusion is stated directly on
the physical position, for every half-open interval of one period. -/
theorem embedded_unit_turn {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → (∀ x, δ≤p.slow.w x) →
      ((∫ s in (0:ℝ)..p.c.period,p.c.k s)=2*π ∨
       (∫ s in (0:ℝ)..p.c.period,p.c.k s)= -(2*π)) →
      ∀ s, InjOn p.X (Ico s (s+p.c.period)) := by
  obtain ⟨R,k⟩ := embedded_by_turn d (show 2*π<4*π by linarith [pi_pos])
  refine ⟨R,fun p i h m => p.simple_iff_injective.mp (k _ i h ?_)⟩
  change p.rotation=2*π ∨ p.rotation= -(2*π) at m
  rcases m with e|e <;> simp [e,abs_of_pos pi_pos]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.embedded_by_turn
#print axioms ClosedSimilarity.Limits.embedded_unit_turn
