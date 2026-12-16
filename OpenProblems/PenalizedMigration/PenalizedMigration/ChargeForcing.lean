import PenalizedMigration.ChargeProjection

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} (z : State h) (t : Icc (0:ℝ) h) (f : ℝ → ℝ) (m : ℝ)
  (sm : ContDiff ℝ 4 f) (rep : reconstructedAngle z.1 t = fun s => (f s:ℂ))
  (scalar : z.2 0 t = (m:ℂ))

include sm rep scalar

theorem phase_field (y : Spectrum h)
    (four : iteratedDeriv 4 (reconstructedAngle z.1 t)=Field.field y t) (s : ℝ) :
    Field.field (phaseForce z-y) t s = (rate f m s:ℂ) := by
  obtain ⟨one,two⟩ := spectral_first_two z.1 t f sm rep
  have sub : phaseForce z-y = (angleRhs z.1-y)+product (meanSpec z.2) (perturbation z.1) := by
    unfold phaseForce
    abel
  rw [sub,Field.field_add,spectral_phase_rate z.1 y t f sm rep four s,
    Field.field_product,mean_field,scalar,perturbation,Field.field_add,Field.field_product,
    two,one,slide_field z.1 t f sm rep,rate,term]
  push_cast
  rfl

theorem loss_zero : totalLoss z 0 t = (drift f m:ℂ) := by
  obtain ⟨one,two⟩ := spectral_first_two z.1 t f sm rep
  have rs : Field.field (Field.stressSpectrum z.1) t = fun s => (stress f s:ℂ) := by
    funext s
    rw [Field.stress_field,one,two,stress]
    push_cast
    rfl
  have qs := square_field z.1 t f sm rep
  have eq : Field.field (product (meanSpec z.2) (square z.1)) t =
      fun s => (m:ℂ)*(squareRate f s:ℂ) := by
    funext s
    rw [Field.field_product,mean_field,scalar,qs]
  have factor (g : ℝ → ℝ) : Field.spaceMean (fun s => (m:ℂ)*(g s:ℂ)) = (m:ℂ)*(average g:ℂ) := by
    rw [←mean_cast,Field.spaceMean,Field.spaceMean,intervalIntegral.integral_const_mul,mul_smul_comm]
  change Field.stressSpectrum z.1 0 t + product (meanSpec z.2) (square z.1) 0 t = _
  rw [←Field.mean_field,←Field.mean_field,rs,eq,mean_cast,factor,drift]
  push_cast
  rfl

theorem charge_zero : chargeForce z 0 t = ((-2*m*drift f m:ℝ):ℂ) := by
  have e : product (meanSpec z.2) (meanSpec (totalLoss z)) 0 t =
      z.2 0 t * totalLoss z 0 t := by
    rw [Field.product_at,tsum_eq_single 0]
    · change keep 0*z.2 0 t*(keep (0-0)*totalLoss z (0-0) t) = _
      simp [keep]
    · intro n hn
      change keep n*z.2 n t*_ = 0
      simp [keep,hn]
  change (-2:ℝ) • product (meanSpec z.2) (meanSpec (totalLoss z)) 0 t = _
  rw [e,scalar,loss_zero z t f m sm rep scalar,Complex.real_smul]
  push_cast
  ring

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.phase_field
#print axioms MigrationGeometry.RestartDuhamel.Charge.loss_zero
#print axioms MigrationGeometry.RestartDuhamel.Charge.charge_zero
