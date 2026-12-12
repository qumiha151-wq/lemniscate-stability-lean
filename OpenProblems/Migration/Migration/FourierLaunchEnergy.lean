import Migration.FourierLaunchActual
import Migration.FourierEarly000Immersion
import Migration.FourierChartRealization

noncomputable section
open MeasureTheory Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel
open MigrationGeometry.RestartDuhamel.ExactInitial Flow PhysicalModes OneSided ProjectedAngle FourierWitness
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

/-- The quadratic estimate on the first registered physical half-interval
holds along the true curve on a positive initial portion. The integration
coordinate u is physical arclength, and the angular coordinate is u/ρ. -/
theorem actual_energy_window {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (R : Realization D ab (fun z=>corrected (-discarded) (initialAngle z+Real.pi))) :
    ∃ h∈Ioc 0 (min R.duration (firstWidth/2)), ∀τ∈Icc 0 h, ∀z d e:ℝ→ℝ,
      (∀u,HasDerivAt z (d u) u) → (∀u,HasDerivAt d (e u) u) → Continuous e →
      z (2*Real.pi*R.metricAt τ)=z 0 → d (2*Real.pi*R.metricAt τ)=d 0 →
      (∫u in (0:ℝ)..2*Real.pi*R.metricAt τ,(R.metricAt τ*clock)^4*
        squareForm 0 (curvature (R.positionAt τ) (u/R.metricAt τ))
          (curvatureGradient (R.positionAt τ) (u/R.metricAt τ))
          (curvatureSecond (R.positionAt τ) (u/R.metricAt τ)) (z u) (d u) (e u))≤
        RiccatiRows.EarlyFallback.envelope (fallback 0)*∫u in (0:ℝ)..2*Real.pi*R.metricAt τ,(z u)^2 := by
  obtain ⟨h,hh,win⟩:=actual_window D ab per start R
  refine ⟨h,hh,?_⟩
  intro τ hτ z d e dz dd ce pz pd
  apply on_realization R (show τ∈Icc 0 R.duration from ⟨hτ.1,hτ.2.trans (hh.2.trans (min_le_left ..))⟩)
    (actual_immersion 0 (timePhase τ)) _ z d e dz dd ce pz pd
  intro x hx
  obtain ⟨_,v,w⟩:=win τ hτ x hx
  exact ⟨v.le.trans (by norm_num),w.le.trans (by norm_num)⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.actual_energy_window
