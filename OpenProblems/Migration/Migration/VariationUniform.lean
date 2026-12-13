import Migration.ContinuationOrbit
import Migration.ContinuationPosition
import Migration.VariationScheduleBase

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate Flow

/-- The spatial speed equals the radius in the native representation,
independently of the moving base point. -/
theorem uniform_native {H r : ℝ} {θ : ℝ → ℝ → ℝ} (p : PhasePath H θ) (hr : 0 < r)
    (b : ℂ) (t x : ℝ) :
    speed (nativeX b r θ t) x = radiusFromPhase r θ t := by
  rw [speed, (p.nativeX_space b r t x).deriv, density, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (metric_positive hr θ t)]
  simp [direction, Complex.norm_exp]

/-- For each positive physical time, the complete orbit is in a
constant-speed parameter with strictly positive speed. -/
theorem uniform_time {γ : ℝ → ℂ} {r : ℝ} {f : ℝ → ℝ} {X : ℝ → ℝ → ℂ}
    {A : ℝ → ℝ → ℝ} (orb : CompleteOrbit γ r f X A) (pg : Function.Periodic γ period)
    (hr : 0 < r) (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (vel : ∀ s, HasDerivAt γ ((r:ℂ) * direction (f s)) s) {t : ℝ} (ht : 0 < t) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, speed (X t) x = R := by
  have cl : ClosedAngle r f := by
    have c : Continuous (fun x => (r:ℂ) * direction (f x)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp sf.continuous).mul continuous_const))
    unfold ClosedAngle
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => vel x)
      (c.intervalIntegrable ..)]
    exact sub_eq_zero.mpr (by simpa only [zero_add] using pg 0)
  obtain ⟨H,θ,_,p,start,reach⟩ := launch_to_time pf sf hr cl ht
  have hH : 0 < H := (p.clock_strict hr).lt_iff_lt.mp (by rwa [runTime_zero, reach])
  refine ⟨radiusFromPhase r θ H, metric_positive hr θ H, ?_⟩
  rw [← reach, orb.realize hH p start H ⟨hH.le,le_rfl⟩]
  exact uniform_native p hr (γ 0) H

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.uniform_native
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.uniform_time

