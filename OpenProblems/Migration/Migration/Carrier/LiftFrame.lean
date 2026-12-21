import Migration.Carrier.RadialDerivative

/-! # The corrected horizontal lift cancels every term containing just the second derivative in its tangent -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Horizontal
variable {U : ℝ → ℂ} (d : ContDiff ℝ ∞ U)

def drive (U : ℝ → ℂ) := deriv (deriv (deriv U))

theorem lift_smooth (h : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (liftU U) :=
  (h.add ((P_smooth.div_const _).mul (smooth_deriv h))).sub
    ((Q_smooth.div_const _).mul (smooth_deriv (smooth_deriv h)))

theorem drive_smooth (h : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (drive U) :=
  smooth_deriv (smooth_deriv (smooth_deriv h))

include d

theorem lift_deriv (x : ℝ) :
    HasDerivAt (liftU U)
      (((deriv U x + shape x*drive U x)/drift)*T x) x := by
  have a := (P_d x).div_const (drift:ℂ)
  have b := (Q_d x).div_const (drift:ℂ)
  apply (((fast d x).add (a.mul (fast (smooth_deriv d) x))).sub
    (b.mul (fast (smooth_deriv (smooth_deriv d)) x))).congr_deriv
  rw [drive,div_mul_eq_mul_div _ _ (T x),add_mul,mul_right_comm (shape x) _ (T x),shape_T]
  have v := Complex.ofReal_ne_zero.mpr drift_pos.ne'
  field_simp
  ring

theorem lift_frame :
    frame (liftU U) = fun x => (deriv U x + shape x*drive U x)/drift := by
  apply frame_eq
  exact funext fun x => (lift_deriv d x).deriv

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lift_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lift_deriv
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.lift_frame
