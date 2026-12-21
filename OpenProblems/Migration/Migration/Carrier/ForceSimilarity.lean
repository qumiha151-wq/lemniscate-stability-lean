import Migration.Carrier.PlaneSimilarity

/-! # Curvature has degree minus one and the elastic force has degree minus three -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}
namespace Similarity
variable (S : Similarity)

theorem tangent (X : ℝ → ℂ) (x : ℝ) :
    Flow.tangent (S.curve X) x = S.rot * Flow.tangent X x := by
  rw [Flow.tangent,Flow.tangent,Flow.arcDerivative,Flow.arcDerivative,deriv_curve,speed,
    Complex.real_smul,Complex.real_smul,lin,mul_inv_rev,Complex.ofReal_mul,mul_assoc,
    ← mul_assoc ((S.scale⁻¹ : ℝ):ℂ),← Complex.ofReal_mul,inv_mul_cancel₀ S.pos.ne',
    Complex.ofReal_one,one_mul,mul_left_comm]

theorem normal (X : ℝ → ℂ) (x : ℝ) :
    Flow.normal (S.curve X) x = S.rot * Flow.normal X x := by
  rw [Flow.normal,Flow.normal,tangent,mul_left_comm]

theorem curvature (X : ℝ → ℂ) (x : ℝ) :
    Flow.curvature (S.curve X) x = S.scale⁻¹ * Flow.curvature X x := by
  rw [Flow.curvature,Flow.curvature,funext (S.tangent X),deriv_const_mul_field,cross,speed]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem gradient (X : ℝ → ℂ) (x : ℝ) :
    Flow.curvatureGradient (S.curve X) x = (S.scale⁻¹)^2 * Flow.curvatureGradient X x := by
  rw [Flow.curvatureGradient,Flow.curvatureGradient,Flow.arcDerivative,Flow.arcDerivative,
    funext (S.curvature X),deriv_const_mul_field,speed,smul_eq_mul,smul_eq_mul,mul_inv_rev]
  ring

theorem second (X : ℝ → ℂ) (x : ℝ) :
    Flow.curvatureSecond (S.curve X) x = (S.scale⁻¹)^3 * Flow.curvatureSecond X x := by
  rw [Flow.curvatureSecond,Flow.curvatureSecond,Flow.arcDerivative,Flow.arcDerivative,
    funext (S.gradient X),deriv_const_mul_field,speed,smul_eq_mul,smul_eq_mul,mul_inv_rev]
  ring

theorem force (X : ℝ → ℂ) (x : ℝ) :
    Flow.force (S.curve X) x = (S.scale⁻¹)^3 * Flow.force X x := by
  rw [Flow.force,Flow.force,second,curvature]
  ring

end Similarity
end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Similarity.curvature
#print axioms MigrationGeometry.Carrier.Gap.Similarity.force
