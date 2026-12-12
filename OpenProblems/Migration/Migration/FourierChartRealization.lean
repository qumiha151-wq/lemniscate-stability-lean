import Migration.FourierEarlyChart
import Migration.ReferencePositiveWindow

noncomputable section
open MeasureTheory Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch
open MigrationGeometry.RestartDuhamel Flow NativeGauge PhysicalModes OneSided FourierWitness EarlySquare RestartTube

/-- Apply a physical chart estimate directly to the position of a smooth true
flow at normalized time τ, with metric equal to its actual length divided by 2π. -/
theorem on_realization {a b : ℝ} {D : ClosedMaterial a b} {ab : a<b} {φ : ℝ→ℝ}
    (R : Realization D ab φ) {τ : ℝ} (ht : τ∈Icc 0 R.duration) {c E : ℝ} {V W : ℝ→ℝ}
    (chart : ChartEstimate c E V W)
    (near : ∀x∈Icc 0 PhysicalModes.period,|deriv (R.phaseAt τ) x-V x|≤1/64 ∧
      |deriv (deriv (R.phaseAt τ)) x-W x|≤5/2)
    (z d e : ℝ→ℝ) (dz : ∀u,HasDerivAt z (d u) u) (dd : ∀u,HasDerivAt d (e u) u)
    (ce : Continuous e) (pz : z (2*Real.pi*R.metricAt τ)=z 0) (pd : d (2*Real.pi*R.metricAt τ)=d 0) :
    (∫u in (0:ℝ)..2*Real.pi*R.metricAt τ,(R.metricAt τ*c)^4*
      squareForm 0 (curvature (R.positionAt τ) (u/R.metricAt τ))
        (curvatureGradient (R.positionAt τ) (u/R.metricAt τ))
        (curvatureSecond (R.positionAt τ) (u/R.metricAt τ)) (z u) (d u) (e u))≤
      E*∫u in (0:ℝ)..2*Real.pi*R.metricAt τ,(z u)^2 := by
  let s:=unfoldTime a b (R.clock τ)
  let f:=R.phaseAt τ
  have hs : s∈(univ:Set ℝ):=mem_univ _
  have sm : ContDiff ℝ 4 f:=R.phase_smooth ht
  have frame:=lifted_slice R.F R.uniform hs f sm (R.lift_at ht)
  have jets:=lifted_jets R.F R.uniform hs f sm (R.lift_at ht)
  have pv:=turn_periodic R.F hs
  have kg:=curvatureGradient_periodic (R.F.position_slice_smooth hs) (R.F.immersion _ hs) (R.F.periodic _ hs)
  have pw : Function.Periodic (bend R.F s) R.F.period:=fun x=>by simp only [bend,kg x]
  rw [jets.1,R.period_eq] at pv
  rw [jets.2,R.period_eq] at pw
  have dj (x : ℝ) : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    rw [show iteratedDeriv 3 f=deriv (iteratedDeriv 2 f) from iteratedDeriv_succ]
    exact (sm.differentiable_iteratedDeriv 2 (by decide) x).hasDerivAt
  have cj : Continuous (iteratedDeriv 3 f) := sm.continuous_iteratedDeriv 3 (by decide)
  apply chart (R.metricAt τ) (R.positionAt τ) (tangent (R.positionAt τ)) (iteratedDeriv 1 f)
    (iteratedDeriv 2 f) (iteratedDeriv 3 f) z d e frame dj cj _ _ _ dz dd ce pz pd
  · simpa only [zero_add] using pv 0
  · simpa only [zero_add] using pw 0
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using near

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.on_realization
