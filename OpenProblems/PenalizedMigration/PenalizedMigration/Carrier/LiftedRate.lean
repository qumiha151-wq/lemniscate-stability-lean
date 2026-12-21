import PenalizedMigration.Carrier.LiftedAverages

/-! # The fourth derivative is unchanged and the lower order terms use the full lift -/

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
variable {z : State h} {f : ℝ → ℝ} {t : Icc (0:ℝ) h} {μ : ℝ}
variable (m : ℝ) (d : ContDiff ℝ ∞ f) (rep : reconstructedAngle z.1 t = fun s => (f s:ℂ))
    (sc : z.2 0 t = (μ:ℂ))
include d rep sc

theorem drive_field {y : Spectrum h}
    (four : iteratedDeriv 4 (reconstructedAngle z.1 t) = Field.field y t) (s : ℝ) :
    Field.field (drive m z - y) t s = (Charge.rate (angle m f) μ s:ℂ) := by
  have j : Field.field (drive m z - y) t s =
      Field.field (drive m z) t s - Field.field y t s := by
    rw [eq_sub_iff_add_eq,← Field.field_add,sub_add_cancel]
  have k : Field.field y t = fun x => ((iteratedDeriv 4 (angle m f) x:ℝ):ℂ) := by
    rw [← four,rep,angle_d4 m (d.differentiable (by decide))]
    exact cast_angular_jet (d.of_le (by decide)) le_rfl
  rw [j,drive,Field.field_add,Field.field_product,mean_field,sc,unforced_field m d rep,
    correction_field m d rep,k,Charge.rate,phaseNonlin,phaseRate]
  push_cast
  ring

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.drive_field
