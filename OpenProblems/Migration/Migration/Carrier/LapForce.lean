import Migration.Carrier.LapGeometry

/-! # Signed curvature and elastic force reverse sign together with the oriented normal -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {F : ℝ → ℝ → ℂ} {X Y : ℝ → ℂ} {c x s t T : ℝ} {m n : ℤ}

theorem lap_curvature (r : c ≠ 0) (X : ℝ → ℂ) :
    Flow.curvature (lap c X) = orientation c • lap c (Flow.curvature X) := by
  funext x
  rw [Flow.curvature,lap_tangent,deriv_const_smul_field,Pi.smul_apply,Pi.smul_apply,
    deriv_lap,cross_sign,orient_unit r,one_mul,lap_speed,lap,lap,Flow.curvature,orientation,smul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem arc_scale {Y : ℝ → ℂ} (a : ℝ) (f : ℝ → ℝ) :
    Flow.arcDerivative Y (a • f) = a • Flow.arcDerivative Y f := by
  funext x
  rw [Pi.smul_apply,Flow.arcDerivative,deriv_const_smul_field,Flow.arcDerivative,smul_comm]

theorem lap_gradient (r : c ≠ 0) (X : ℝ → ℂ) :
    Flow.curvatureGradient (lap c X) = lap c (Flow.curvatureGradient X) := by
  rw [Flow.curvatureGradient,lap_curvature r,arc_scale,lap_arc,smul_smul,orient_unit r,one_smul]
  rfl

theorem lap_second (r : c ≠ 0) (X : ℝ → ℂ) :
    Flow.curvatureSecond (lap c X) = orientation c • lap c (Flow.curvatureSecond X) := by
  rw [Flow.curvatureSecond,lap_gradient r,lap_arc]
  rfl

theorem lap_force (r : c ≠ 0) (X : ℝ → ℂ) (x : ℝ) :
    Flow.force (lap c X) x = orientation c * Flow.force X (c*x) := by
  rw [Flow.force,lap_second r,lap_curvature r,Pi.smul_apply,Pi.smul_apply,lap,lap,
    smul_eq_mul,smul_eq_mul,Flow.force,mul_pow,show orientation c ^ 3 = orientation c by
      rw [pow_succ,sq,orient_unit r,one_mul]]
  ring

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.lap_curvature
#print axioms MigrationGeometry.Carrier.Degree.lap_gradient
#print axioms MigrationGeometry.Carrier.Degree.lap_force
