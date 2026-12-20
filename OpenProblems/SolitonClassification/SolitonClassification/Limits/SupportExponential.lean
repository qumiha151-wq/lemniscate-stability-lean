import SolitonClassification.Limits.ExponentialPitch

/-! # The exponential theorem for an arbitrary periodic support, in the original variables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius

/-- A periodic support needs no angle or closure condition.
The marked point o can be any maximum of the physical stress. -/
theorem support_exponential {δ : ℝ} (d : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ {a b L : ℝ} (y : PeriodicSupportProfile a b L), 0<L →
      (a^2+b^2=1 ∨ a=1) → (¬∃ k, ∀ t, y.k t=k) →
      ∀ o : ℝ, (∀ t, magnitude y t≤magnitude y o) →
      (∀ t, δ*magnitude y o≤magnitude y t) →
      |b/a| ≤ C*Real.exp (-c*magnitude y o) ∧ |b| ≤ C*Real.exp (-c*magnitude y o) := by
  obtain ⟨c,C,i,j,h⟩ := circuit_exponential_pitch d
  refine ⟨c,C,i,j,fun {a b L} y l e v o m s => ?_⟩
  let p : Exponential.Circuit := ⟨a,b,Pitch.ofSupport y l v,
    y.dilation_pos l,e,o,m⟩
  apply h p
  obtain ⟨t,_,q,_⟩ := p.least_stress
  rw [←q,p.scaled_size,le_div_iff₀ p.Hp]
  exact s _

theorem exponential_pitch {δ : ℝ} (d : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ p : Profile, δ≤p.minimumStress →
      |p.b/p.a| ≤ C*Real.exp (-c*p.H) ∧ |p.b| ≤ C*Real.exp (-c*p.H) := by
  obtain ⟨c,C,i,j,h⟩ := support_exponential d
  refine ⟨c,C,i,j,fun p m => ?_⟩
  apply h (p.c.centeredSupportProfile p.law) p.c.period_pos p.normalized p.varies p.o p.peak
  intro t
  obtain ⟨_,_,_,s⟩ := p.least_stress
  have w := m.trans (s ((t-p.o)/p.A))
  rw [p.slow_size,Profile.arcAt,mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel,
    p.A_sq,le_div_iff₀ p.Hp] at w
  exact w

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.support_exponential
#print axioms ClosedSimilarity.Limits.exponential_pitch
