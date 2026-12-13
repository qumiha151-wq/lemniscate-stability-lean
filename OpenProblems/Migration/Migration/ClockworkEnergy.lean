import Migration.ClockworkSplit
import Migration.ClockworkMotion

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

variable {I : Set ℝ} (C : SmoothPeriodicImmersion I) {t : ℝ}

theorem drift_energy (ht : t ∈ I) (per : C.period = period)
    {R d k V M : ℝ} (kp : 0 < k) (un : ∀ x, speed (C.position t) x = R)
    (rateR : ∀ x, deriv (fun s => speed (C.position s) x) t = d)
    (v : ∀ x, |R/k*curvature (C.position t) x| ≤ V)
    (l2 : (∫ x in (0:ℝ)..period, (C.frameNormal t x)^2) ≤ period * M^2) (x : ℝ) :
    d^2 + (2*(C.frameTangential t x-C.frameTangential t 0)/period)^2 ≤ (k*V*M)^2 := by
  have pw : Function.Periodic (C.frameTangential t) period := by
    rw [← per]
    intro z
    simp only [SmoothPeriodicImmersion.frameTangential,C.velocity_periodic ht z,
      tangent_periodic (C.position_slice_smooth ht) (C.periodic t ht) z]
  let g := fun y => R * curvature (C.position t) y * C.frameNormal t y
  have cz := (C.frameNormal_smooth ht).continuous
  have cg : Continuous g := (continuous_const.mul
    (curvature_smooth (C.position_slice_smooth ht) (C.immersion t ht)).continuous).mul cz
  apply drift_split pw cg _ _ x
  · intro z
    have h := motion_frame_tangent C ht z
    rwa [un,rateR] at h
  · calc
      (∫ y in (0:ℝ)..period, (g y)^2) ≤
          ∫ y in (0:ℝ)..period, (k*V)^2*(C.frameNormal t y)^2 := by
        apply intervalIntegral.integral_mono_on period_pos.le ((cg.pow 2).intervalIntegrable ..)
          ((continuous_const.mul (cz.pow 2)).intervalIntegrable ..)
        intro z _
        change (R*curvature (C.position t) z*C.frameNormal t z)^2 ≤
          (k*V)^2*(C.frameNormal t z)^2
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [show R*curvature (C.position t) z = k*(R/k*curvature (C.position t) z) by field_simp,
          mul_pow,mul_pow k V]
        exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp (v z)).1 (abs_le.mp (v z)).2)
          (sq_nonneg _)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left l2 (sq_nonneg (k*V))).trans_eq (by ring)

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.drift_energy
