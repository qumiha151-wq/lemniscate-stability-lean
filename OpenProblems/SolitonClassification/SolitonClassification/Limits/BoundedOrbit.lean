import SolitonClassification.Limits.UniformSamples

/-! # The two signed readings satisfy the uniform hypotheses of the iteration -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

theorem bounded {L : ℝ} (h : Envelope p L) :
    (laws g).Bounded (2*L^7) := by
  have u := h.large
  have c (n : ℕ) (f : Wave) :
      (L^7)^(n+1)*‖f‖+(L^7)^(n+1)*‖f‖ ≤ (2*L^7)^(n+1)*‖f‖ := by
    rw [←two_mul,←mul_assoc,mul_pow]
    gcongr
    exact le_self_pow₀ (by norm_num) (by omega)
  refine ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ u),?_,?_⟩
  · intro n i j k a m f
    change |Q g true n _-Q g false n _|≤_
    exact (abs_sub _ _).trans ((add_le_add (Q_bound g h true n i j k a (by omega) f)
      (Q_bound g h false n i j k a (by omega) f)).trans (c n f))
  intro n i j k a m f
  change |p.b*(Q g true n _+Q g false n _)|≤_
  rw [abs_mul,mul_comm _ (|p.b|),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ((add_le_add
    (Q_bound g h true n i j k a m f) (Q_bound g h false n i j k a m f)).trans
    (c n f))) (abs_nonneg _)

theorem high {δ : ℝ} (d : 0<δ) :
    ∃ R c : ℝ, 0<c ∧ ∀ p : Circuit, R≤p.H → δ≤p.minimumStress →
      |p.b| ≤ 2*Real.exp (-c*p.H) := by
  obtain ⟨L,u,j⟩ := common_envelope d
  obtain ⟨R,h⟩ := Circuit.high_chart d
  let J := 2*L^7
  have v : 1≤J := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ u)
  refine ⟨max R (Laws.threshold J*√2),Laws.exponent J/√2,
    div_pos (Laws.exponent_pos v) (by positivity),fun p i m => ?_⟩
  obtain ⟨a,k⟩ := max_le_iff.mp i
  obtain ⟨g⟩ := h p a m
  have z : Laws.threshold J≤p.slow.rate := by rwa [p.rate_eq,le_div_iff₀ (by positivity)]
  have y := (laws g).exponential (bounded g (j p m)) z
  rw [p.rate_eq] at y
  rw [show -(Laws.exponent J/√2)*p.H= -Laws.exponent J*(p.H/√2) by ring]
  exact y

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.bounded
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.high
