import SolitonClassification.Limits.SupportLimit

/-! # Energy and length of actual periods with a finite limiting length -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem measured_moments {u : ℕ → ℝ} {L : ℝ} (e : Y 0=0)
    (l : Tendsto u atTop (𝓝 L)) (h : ∀ n, 0<u n)
    (f : ∀ n, Function.Periodic (p n).slow.w (u n)) :
    0<L ∧ ∀ s, W s=0 →
      Moments Y W s (s+L) ∧
      (∫ x in (0:ℝ)..L, radius W x)=π/(2*omega0)*radiiMoment Y W s (s+L) 2 ∧
      Tendsto (fun n => (p n).slow.primitive (u n)) atTop
        (𝓝 (minEnergy*radiiMoment Y W s (s+L) 3)) := by
  have k : Chain Y W := ⟨Profile.full_trace a,e⟩
  have r := a.positive_period e l h f
  refine ⟨r,fun s hs => ?_⟩
  obtain ⟨m,b,g⟩ := k.period_moments r (a.scalar_period l f) hs
  exact ⟨m,b,by rw [←g];exact Profile.moving a l⟩

/-- A cut at the beginning of the marked traversal is always available. -/
theorem closed_moments {L : ℝ} (e : Y 0=0)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) :
    let s := leftEnd W 0
    0<L ∧ Moments Y W s (s+L) ∧
      (∫ x in (0:ℝ)..L, radius W x)=π/(2*omega0)*radiiMoment Y W s (s+L) 2 ∧
      Tendsto (fun n => (p n).energy) atTop
        (𝓝 (minEnergy*radiiMoment Y W s (s+L) 3)) := by
  let s := leftEnd W 0
  have k : Chain Y W := ⟨Profile.full_trace a,e⟩
  have w := Profile.closed_trace a l
  obtain ⟨m,b,g⟩ := k.period_moments w.positive
    (show Function.Periodic (fun t => ‖W t‖) L from w.wp.comp (fun z => ‖z‖))
    (show W s=0 from (k.endpoints k.center).2.2.1)
  exact ⟨w.positive,m,b,by rw [←g];exact Profile.energy_limit a l⟩

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.measured_moments
#print axioms ClosedSimilarity.Limits.Convergence.closed_moments
