import Migration.FluxPolynomial
import Migration.FluxIntegral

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


namespace LocalRate


/-- Integrating the actual angular defect requires a single quadratic
moment. All time changes and all factors of the width are explicit. -/
theorem defect_moment {F : Series} {p : AngularPiece}
    (hf : ∀ s x, p.f s x = realVal F (1-2*s/p.S) x + Real.pi) :
    p.S * (∫ s in (0:ℝ)..p.S, p.defectSize s ^ 2) = moment (loadS p.S F) := by
  have h (s : ℝ) :
      average (fun x => (realVal (loadS p.S F) (1-2*s/p.S) x)^2) =
      p.S^2 * p.defectSize s ^ 2 := by
    rw [p.size_sq,average,average,← mul_div_assoc,← intervalIntegral.integral_const_mul]
    apply congrArg (fun r : ℝ => r/period)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le period_pos.le] at hx
    exact congrArg (fun r : ℝ => r^2) (load_eq hf s x hx) |>.trans (mul_pow ..)
  have v := moment_rescale (loadS p.S F) p.size
  simp_rw [h] at v
  rw [intervalIntegral.integral_const_mul,sq,mul_assoc] at v
  exact mul_left_cancel₀ p.size.ne' v

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.defect_moment
