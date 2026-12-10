import Migration.ClosureResidualL2
import Migration.ReferenceImmersion

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial
set_option exponentiation.threshold 600

/-- The exact residual energy in the denominator-2^270 certificate gives
    the quoted absolute error for the actual mean of the initial tangent. -/
theorem discarded_of_residual_energy (v:List ResidualL2.Row)
    (distinct:(v.map Prod.fst).Nodup)
    (identity:discarded=average (fun x=>field x*(-(ResidualL2.signal v x)/(2:ℂ)^270)))
    (mass:ResidualL2.energy v=
      6040945263893380476028243149674027057860434196061664760599467265980355120965538292771304164711424) :
    ‖discarded‖≤1296/(10:ℝ)^36 := by
  have sm:=raw_smooth referenceModes
  have cf:Continuous field:=by
    have ct:Continuous initialAngle:=sm.continuous
    unfold field GeometricRate.direction
    fun_prop
  have bound:=ResidualL2.unit_mean_sq v distinct field cf
    (fun x=>ProjectedAngle.unit_direction (initialAngle x))
  change ‖average (fun x=>field x*ResidualL2.signal v x)‖^2≤(ResidualL2.energy v:ℝ) at bound
  let A:=average (fun x=>field x*ResidualL2.signal v x)
  let c:ℂ:=-((2:ℂ)^270)⁻¹
  have factor:discarded=A*c:=by
    rw [identity]
    have h:(fun x=>field x*(-(ResidualL2.signal v x)/(2:ℂ)^270))=
        fun x=>(field x*ResidualL2.signal v x)*c:=by
      funext x; dsimp only [c]; ring
    rw [h]
    unfold A average
    rw [intervalIntegral.integral_mul_const,smul_mul_assoc]
  have n:‖c‖=((2:ℝ)^270)⁻¹:=by simp [c,norm_pow]
  rw [factor,norm_mul,n]
  rw [mass] at bound
  change ‖A‖^2≤_ at bound
  have sq:‖A‖^2≤((1296/(10:ℝ)^36)*2^270)^2:=by
    exact bound.trans (by norm_num)
  have lin:‖A‖≤(1296/(10:ℝ)^36)*2^270:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp sq
  rw [←div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^270)).mpr lin

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.discarded_of_residual_energy
