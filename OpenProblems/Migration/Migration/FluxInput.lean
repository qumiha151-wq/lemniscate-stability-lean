import Migration.LocalFinal
import Migration.LaurentSlabEstimate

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


namespace AngularPiece

open Laurent
variable (p : AngularPiece)

/-- The plus sign comes from the reverse physical clock. -/
def defectAngle (s x : ℝ) : ℝ :=
  deriv (fun u => p.f u x) s + phaseRate (p.f s) x

def defectField (s x : ℝ) : ℂ :=
  (p.defectAngle s x:ℂ) * Complex.I * direction (p.f s x)

def defectSize (s : ℝ) : ℝ :=
  Real.sqrt (average fun x => p.defectAngle s x ^ 2)

theorem defect_smooth : ContDiff ℝ ∞ (Function.uncurry p.defectAngle) := by
  have r : ContDiff ℝ ∞ (fun z : ℝ × ℝ => phaseRate (p.f z.1) z.2) :=
    (Jets.frozen (H:=0) p.sf 0).phase_rate.regular.slice_smooth (t:=0) ⟨le_rfl,le_rfl⟩
  have eq : (fun z : ℝ × ℝ => deriv (fun u => p.f u z.2) z.1) =
      fun z => fderiv ℝ (Function.uncurry p.f) z (1,0) := by
    funext z
    exact ((p.sf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have v : ContDiff ℝ ∞ (fun z : ℝ × ℝ => deriv (fun u => p.f u z.2) z.1) := by
    rw [eq]
    exact (p.sf.fderiv_right (by simp)).clm_apply contDiff_const
  exact v.add r

theorem defect_cont (s : ℝ) : Continuous (p.defectField s) := by
  have c : Continuous (p.defectAngle s) :=
    p.defect_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have d : Continuous (p.f s) :=
    p.sf.continuous.comp (continuous_const.prodMk continuous_id)
  exact ((Complex.continuous_ofReal.comp c).mul continuous_const).mul
    ((Complex.continuous_ofReal.comp d).mul continuous_const).cexp

theorem size_cont : Continuous p.defectSize :=
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun s x => p.defectAngle s x ^ 2) (by
      change Continuous (fun z : ℝ × ℝ => (Function.uncurry p.defectAngle z)^2)
      exact (continuous_pow 2).comp p.defect_smooth.continuous)
    0 period).div_const _).sqrt

theorem size_sq (s : ℝ) : p.defectSize s ^ 2 = average fun x => p.defectAngle s x ^ 2 := by
  rw [defectSize,Real.sq_sqrt]
  exact div_nonneg (intervalIntegral.integral_nonneg_of_forall period_pos.le
    (fun _ => sq_nonneg _)) period_pos.le

theorem field_energy (s : ℝ) : circleEnergy (p.defectField s) = p.defectSize s ^ 2 := by
  rw [size_sq,average,div_eq_inv_mul]
  change period⁻¹ * (∫ x in (0:ℝ)..period, ‖p.defectField s x‖^2) = _
  simp only [defectField,norm_mul,Complex.norm_I,dir_unit,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.defect_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.defect_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.size_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.size_sq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.field_energy
