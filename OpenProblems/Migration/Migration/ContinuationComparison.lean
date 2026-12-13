import Migration.ContinuationPosition
import Migration.ContinuationEnvelope

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


/-- At a common native time, bound the absolute position error (including
translation) and the difference in elapsed physical time. No auxiliary
pathwise bounds on angles or higher derivatives are hypotheses. -/
theorem PhasePath.comparison {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}
    (p : PhasePath h θ) (q : PhasePath k ψ) (a b : ℂ)
    {r s E L Y T : ℝ} (hr : 0<r) (hs : 0<s) (he : 0≤E)
    (lr : r ≤ L) (ls : s ≤ L) (ir : jetEn 1 (θ 0) ≤ E*r) (is' : jetEn 1 (ψ 0) ≤ E*s)
    (yr : jetEn 2 (θ 0) ≤ Y) (ys : jetEn 2 (ψ 0) ≤ Y)
    {t : ℝ} (ht : t ∈ Icc 0 h) (ht' : t ∈ Icc 0 k)
    (tr : runTime r θ t ≤ T) (ts : runTime s ψ t ≤ T) :
    let R := L+(E^3/period)*T
    let B := jetCeiling E L Y T
    let e := errorScale B t (θ 0) (ψ 0)
    let d := logScale B t r s e
    |runTime r θ t-runTime s ψ t| ≤ t*(4*R^4*d) ∧
    ∀ x∈Icc 0 period, ‖nativeX a r θ t x - nativeX b s ψ t x‖ ≤
      ‖meanX (nativeX a r θ 0) - meanX (nativeX b s ψ 0)‖ +
        t*driftCost R B e d + (R*(2*e)+R*d)*period := by
  have fr := p.jet_ceiling hr he lr ir yr ht tr
  have fs := q.jet_ceiling hs he ls is' ys ht' ts
  have mr := p.metric_ceiling hr he lr ir ht tr
  have ms := q.metric_ceiling hs he ls is' ht' ts
  have hb := jetCeiling_ge E L Y T
  obtain ⟨en,rad,clock⟩ := p.error_envelope q hr hs ht ht' hb mr ms fr fs
  exact ⟨clock,p.position_bound q hr hs a b ht ht' hb (Real.sqrt_nonneg _) mr rad fr fs en⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.comparison
