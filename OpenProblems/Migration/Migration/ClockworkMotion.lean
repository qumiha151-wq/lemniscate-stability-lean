import Migration.ClockworkRegular

open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open Flow

variable {I : Set ℝ} (C : SmoothPeriodicImmersion I) {t : ℝ}

/-- Fixed-label curvature rate, with the normal and tangential components
specified only at the time of differentiation. -/
theorem motion_curvature (ht : t ∈ I) {Z W : ℝ → ℝ}
    (hz : ∀ x, Z x = inner ℝ (C.velocity t x) (normal (C.position t) x))
    (hw : ∀ x, W x = inner ℝ (C.velocity t x) (tangent (C.position t) x)) (x : ℝ) :
    HasDerivAt (fun r => curvature (C.position r) x)
      (scalarArcJet (C.position t) Z 2 x + curvature (C.position t) x ^ 2 * Z x +
        W x * curvatureGradient (C.position t) x) t := by
  rw [show Z = C.frameNormal t from funext hz, show W = C.frameTangential t from funext hw]
  exact C.material_curvature_hasDerivAt ht x

/-- The spatial derivative of tangential velocity is the sum of metric
stretching and the signed normal contribution. -/
theorem motion_frame_tangent (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (C.frameTangential t)
      (deriv (fun r => speed (C.position r) x) t +
        speed (C.position t) x * curvature (C.position t) x * C.frameNormal t x) x := by
  have d := hasDerivAt_speed_smul_arcDerivative (C.immersion t ht)
    ((C.frameTangential_smooth ht).differentiable (by simp)) x
  apply d.congr_deriv
  rw [(C.speed_time_hasDerivAt ht x).deriv, (C.velocityGradient_components ht x).1,
    smul_eq_mul]
  ring

theorem motion_tangent (ht : t ∈ I) {Z W : ℝ → ℝ}
    (hz : ∀ x, Z x = inner ℝ (C.velocity t x) (normal (C.position t) x))
    (hw : ∀ x, W x = inner ℝ (C.velocity t x) (tangent (C.position t) x)) (x : ℝ) :
    HasDerivAt W (deriv (fun r => speed (C.position r) x) t +
      speed (C.position t) x * curvature (C.position t) x * Z x) x := by
  rw [show Z = C.frameNormal t from funext hz, show W = C.frameTangential t from funext hw]
  exact motion_frame_tangent C ht x

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.motion_curvature
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.motion_frame_tangent
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.motion_tangent
