import Migration.ProjectionJets
import Migration.ReferenceLaunchPhaseBounds

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow GeometricRate PhysicalModes ProjectedAngle MaterialGauge OneSided

abbrev launchLabel {a b : ℝ} (D : ClosedMaterial a b) (ab : a < b) :=
  uniformLabel (folded D ab.le) PhysicalModes.period 0

def materialPhase {a b : ℝ} (D : ClosedMaterial a b) (ab : a < b) (x : ℝ) :=
  initialAngle (launchLabel D ab x) + Real.pi

def metricFactor := inverseDensity (launchRadius / 8) (-discarded)

theorem negative_mean_small : ‖-discarded‖ < 1 := by simpa using discarded_lt_one

theorem speed_residual (x : ℝ) :
    speed curve x = 8 * ‖residual (-discarded) (initialAngle x + Real.pi)‖ := by
  let p := initialAngle x + Real.pi
  have d := (reflected_deriv ((raw_smooth referenceModes).differentiable (by simp)) discarded center x).deriv
  change deriv curve x = (8:ℂ) * (direction p - -discarded) at d
  have cancel : direction p * direction (-p) = 1 := by
    unfold direction
    rw [←Complex.exp_add,Complex.ofReal_neg,neg_mul,add_neg_cancel,Complex.exp_zero]
  have e : direction p - -discarded = direction p * residual (-discarded) p := by
    unfold ProjectedAngle.residual
    linear_combination -discarded * cancel
  rw [speed,d,e,norm_mul,norm_mul,unit_direction,one_mul]
  norm_num [p]

variable {a b : ℝ} (D : ClosedMaterial a b) (ab : a < b)
variable (per : D.period = PhysicalModes.period) (start : D.position a = curve)

include per start in
theorem launchLabel_density (x : ℝ) :
    HasDerivAt (launchLabel D ab) (metricFactor (materialPhase D ab x)) x := by
  have h := uniformLabel_deriv (folded D ab.le) (mem_univ 0) PhysicalModes.period x
  have first : (folded D ab.le).position 0 = curve := by
    change D.position (foldTime a b 0) = curve
    rwa [fold_start]
  have radius : uniformRadius (folded D ab.le) PhysicalModes.period 0 = launchRadius := by
    change (∫s in 0..D.period,speed ((folded D ab.le).position 0) s)/_ = _
    rw [first,per]
    rfl
  apply h.congr_deriv
  rw [radius,first,speed_residual,metricFactor,inverseDensity_eq negative_mean_small]
  change (8 * ‖residual (-discarded) (materialPhase D ab x)‖)⁻¹ * launchRadius =
    launchRadius / 8 / ‖residual (-discarded) (materialPhase D ab x)‖
  rw [mul_inv_rev]
  ring

include per start in
theorem materialPhase_derivative (x : ℝ) :
    HasDerivAt (materialPhase D ab)
      (rawSlope (launchLabel D ab x) * metricFactor (materialPhase D ab x)) x :=
  ((angle_deriv _).comp x (launchLabel_density D ab per start x)).add_const Real.pi

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.launchLabel_density
