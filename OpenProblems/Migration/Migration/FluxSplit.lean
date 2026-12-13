import Migration.FluxInput
import Migration.FluxDerivative
import Migration.FluxMean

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

/-- The constant mode of the differentiated velocity error. -/
def closureRate (s : ℝ) : ℂ :=
  (logRate (p.f s):ℂ) * centreDir p.f s + deriv (centreDir p.f) s

theorem mismatch_slope (s x : ℝ) :
    HasDerivAt (p.mismatch s) (p.defectField s x - p.closureRate s) x := by
  have cf : ContDiff ℝ ∞ (p.f s) := p.sf.comp (contDiff_const.prodMk contDiff_id)
  have z : HasDerivAt (centeredPrimitive (p.f s))
      (direction (p.f s x) - centreDir p.f s) x := by
    simpa only [meanX,centreDir,div_eq_inv_mul] using centeredPrimitive_deriv cf.continuous x
  have c := (z.const_mul (logRate (p.f s):ℂ)).const_add (-centerRate (p.f s))
  apply ((c.add (p.time_space s x)).add
    (velocity_spatial_derivative (cf.of_le (by decide)) x)).congr_deriv
  simp only [closureRate,defectField,defectAngle,logRate,Complex.ofReal_add]
  ring

theorem mismatch_edge (s : ℝ) : p.mismatch s period = p.mismatch s 0 := by
  have cf : ContDiff ℝ ∞ (p.f s) := p.sf.comp (contDiff_const.prodMk contDiff_id)
  simp only [mismatch,localVelocity,centeredPrimitive_edge,
    velocity_seam (cf.of_le (by decide)) (p.pf s)]

theorem closure_mean (s : ℝ) : coeff (p.defectField s) 0 = p.closureRate s := by
  have c := p.defect_cont s
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=period)
    (fun x _ => p.mismatch_slope s x)
    ((c.sub continuous_const).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (c.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,p.mismatch_edge,sub_self] at v
  rw [coeff_zero,sub_eq_zero.mp v,smul_smul,inv_mul_cancel₀ period_pos.ne',one_smul]

theorem mismatch_primitive (s : ℝ) : MeanPrimitive (p.defectField s) (p.mismatch s) := by
  refine ⟨p.mismatch_edge s,?_,fun x => ?_⟩
  · have e := p.mismatch_mean s
    rw [meanX,div_eq_zero_iff] at e
    rw [coeff_zero,e.resolve_right (Complex.ofReal_ne_zero.mpr period_pos.ne'),smul_zero]
  · rw [p.closure_mean]
    exact p.mismatch_slope s x

/-- The mean direction and the velocity error share one square budget. -/
theorem split_energy (s : ℝ) :
    ‖p.closureRate s‖^2 + circleEnergy (p.mismatch s) ≤ p.defectSize s ^ 2 := by
  rw [← p.closure_mean,← p.field_energy]
  exact (p.mismatch_primitive s).energy (p.defect_cont s)

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mismatch_slope
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mismatch_edge
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.closure_mean
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mismatch_primitive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.split_energy
