import PenalizedMigration.Carrier.LiftedStress

/-! # Identify the free and penalized angular nonlinearities as ordinary functions -/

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

theorem slide_field :
    Field.field (Field.primitive (squareK m x)) t =
      fun s => (slide (angle m f) s:ℂ) := by
  have sm : ContDiff ℝ 4 (angle m f) := (smooth_angle m d).of_le (by decide)
  have cont : Continuous (cumulative (angle m f)) := continuous_iff_continuousAt.mpr
    (fun s => (cumulative_deriv sm s).continuousAt)
  symm
  apply Field.primitive_actual
  · intro s
    rw [square_field m d rep,mean_cast]
    simpa only [slide,Complex.ofReal_sub] using
      (((cumulative_deriv sm s).sub_const (AngleRecovery.average (cumulative (angle m f)))).ofReal_comp)
  rw [mean_cast]
  have hz : AngleRecovery.average (slide (angle m f)) = 0 := by
    unfold slide AngleRecovery.average
    rw [intervalIntegral.integral_sub (cont.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp [PhysicalModes.period_pos.ne']
    ring
  rw [hz,Complex.ofReal_zero]

theorem unforced_field (s : ℝ) :
    Field.field (unforced m x) t s = (phaseNonlin (angle m f) s:ℂ) := by
  obtain ⟨j,k⟩ := fields m (d.of_le (by decide)) rep
  rw [unforced,Field.field_add,Field.field_real_smul,Field.field_product,Field.field_product,
    square_field m d rep,j,k,unweighted_field m d rep]
  simp only [squareRate,phaseNonlin]
  push_cast
  rw [mul_assoc]

theorem correction_field (s : ℝ) :
    Field.field (correction m x) t s = (term (angle m f) s:ℂ) := by
  obtain ⟨j,k⟩ := fields m (d.of_le (by decide)) rep
  rw [correction,Field.field_add,Field.field_product,j,k,slide_field m d rep]
  simp only [term]
  push_cast
  rfl

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.slide_field
#print axioms MigrationGeometry.Carrier.Winding.unforced_field
#print axioms MigrationGeometry.Carrier.Winding.correction_field
