import PenalizedMigration.Carrier.LiftedNonlinearity

/-! # Identify the scalar loss and its mean without assuming zero total rotation -/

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

theorem loss_mean : loss m z 0 t = (Charge.drift (angle m f) μ:ℂ) := by
  have eq : Field.field (product (meanSpec z.2) (squareK m z.1)) t =
      fun s => (μ:ℂ)*(squareRate (angle m f) s:ℂ) := by
    funext s
    rw [Field.field_product,mean_field,sc,square_field m d rep]
  have factor (g : ℝ → ℝ) : Field.spaceMean (fun s => (μ:ℂ)*(g s:ℂ)) =
      (μ:ℂ)*(AngleRecovery.average g:ℂ) := by
    rw [←mean_cast,Field.spaceMean,Field.spaceMean,intervalIntegral.integral_const_mul,
      mul_smul_comm]
  change strain m z.1 0 t + product (meanSpec z.2) (squareK m z.1) 0 t = _
  rw [←Field.mean_field,←Field.mean_field,strain_field m d rep,eq,mean_cast,factor,Charge.drift]
  push_cast
  rfl

theorem scalar_mean : scalar m z 0 t = ((-2*μ*Charge.drift (angle m f) μ:ℝ):ℂ) := by
  have e : product (meanSpec z.2) (meanSpec (loss m z)) 0 t =
      z.2 0 t * loss m z 0 t := by
    rw [Field.product_at,tsum_eq_single 0]
    · change keep 0*z.2 0 t*(keep (0-0)*loss m z (0-0) t) = _
      simp [keep]
    intro n hn
    change keep n*z.2 n t*_ = 0
    simp [keep,hn]
  change (-2:ℝ) • product (meanSpec z.2) (meanSpec (loss m z)) 0 t = _
  rw [e,sc,loss_mean m d rep sc,Complex.real_smul]
  push_cast
  ring

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.loss_mean
#print axioms MigrationGeometry.Carrier.Winding.scalar_mean
