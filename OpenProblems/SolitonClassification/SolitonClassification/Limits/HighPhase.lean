import SolitonClassification.Limits.PhaseChart
import SolitonClassification.Limits.MinimumStressLimit

/-! # Uniform phase invertibility from a positive stress floor -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Profile
variable (p : Profile)

theorem rate_eq : p.slow.rate=p.H/√2 := by rw [Motion.rate,←p.A_sq];rfl

theorem speed_bound {δ : ℝ} (d : 0<δ) (h : δ≤p.minimumStress) (x : ℝ) :
    |p.slow.speed x-√(p.slow.w x)|≤ universal/(2*δ)/p.slow.rate := by
  obtain ⟨_,_,_,k⟩ := p.least_stress
  have i := h.trans (k x)
  have j := p.slow.rate_pos
  apply (p.slow.speed_error (d.trans_le i)).trans
  have c := p.sized.force x
  have b := (abs_nonneg _).trans c
  gcongr

end Profile

theorem phase_floor {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → ∀ t, √δ/2≤p.slow.speed t := by
  have c := Real.sqrt_pos.mpr d
  refine ⟨Profile.universal/(2*δ)/(√δ/2)*√2,fun p k h t => ?_⟩
  obtain ⟨_,_,_,g⟩ := p.least_stress
  have j : Profile.universal/(2*δ)/p.slow.rate≤√δ/2 := by
    rw [div_le_iff₀ p.slow.rate_pos,mul_comm _ p.slow.rate,←div_le_iff₀ (by positivity : 0<√δ/2),
      p.rate_eq,le_div_iff₀ (by positivity)]
    exact k
  linarith [(abs_le.mp ((p.speed_bound d h t).trans j)).1,Real.sqrt_le_sqrt (h.trans (g t))]

theorem high_chart {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → Nonempty p.slow.Chart := by
  obtain ⟨R,r⟩ := phase_floor d
  refine ⟨R,fun p k h => ?_⟩
  obtain ⟨_,_,_,g⟩ := p.least_stress
  exact p.slow.chart_exists (fun t => d.trans_le (h.trans (g t)))
    (by positivity : 0<√δ/2) (r _ k h)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.high_chart
