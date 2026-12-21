import PenalizedMigration.Carrier.LiftedAngle

/-! # Recover the curvature square and the full nonlinear stress with its constant part -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
variable {x : Spectrum h} {f : ℝ → ℝ} {t : Icc (0:ℝ) h}
variable (m : ℝ) (d : ContDiff ℝ ∞ f) (rep : reconstructedAngle x t = fun s => (f s:ℂ))
include d rep

theorem square_field :
    Field.field (squareK m x) t = fun s => (squareRate (angle m f) s:ℂ) := by
  funext s
  rw [squareK,Field.field_product,(fields m (d.of_le (by decide)) rep).1,squareRate]
  simp only [pow_two,Complex.ofReal_mul]

theorem strain_field :
    Field.field (strain m x) t = fun s => (AngleRecovery.stress (angle m f) s:ℂ) := by
  funext s
  rw [strain,Field.field_add,Field.field_real_smul,Field.field_product,Field.field_product,
    (fields m (d.of_le (by decide)) rep).2,square_field m d rep]
  simp only [squareRate,AngleRecovery.stress]
  push_cast
  ring

theorem unweighted_field :
    Field.field (Field.primitive (strain m x)) t =
      fun s => ((integralStress (angle m f) s - AngleRecovery.average (integralStress (angle m f)):ℝ):ℂ) := by
  have sm := smooth_angle m d
  have cont : Continuous (integralStress (angle m f)) := continuous_iff_continuousAt.mpr
    (fun s => (integralStress_deriv sm s).continuousAt)
  symm
  apply Field.primitive_actual
  · intro s
    rw [strain_field m d rep,mean_cast]
    simpa only [Complex.ofReal_sub] using
      (((integralStress_deriv sm s).sub_const
        (AngleRecovery.average (integralStress (angle m f)))).ofReal_comp)
  rw [mean_cast]
  have hz : AngleRecovery.average (fun s =>
      integralStress (angle m f) s - AngleRecovery.average (integralStress (angle m f))) = 0 := by
    unfold AngleRecovery.average
    rw [intervalIntegral.integral_sub (cont.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp [PhysicalModes.period_pos.ne']
    ring
  rw [hz,Complex.ofReal_zero]

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.strain_field
#print axioms MigrationGeometry.Carrier.Winding.unweighted_field
