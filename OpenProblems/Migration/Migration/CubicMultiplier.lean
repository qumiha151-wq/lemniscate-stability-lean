import Migration.CubicLocal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A saturated multiplier for the spatial derivative of the curvature.
Its first derivative vanishes at both endpoints of the permitted band. -/
def saturated (m w : ℝ) := 3*m^2*w - w^3

def multiplierSlope (m v w j : ℝ) := w * saturated m w + 3*v*j*(m^2-w^2)

theorem multiplier_lower {m v w j B : ℝ} (hw : |w| ≤ m) (prod : |v*j| ≤ B)
    (ratio : 4*m^2 ≤ 3*B) :
    3*m^2*(2*w^2-B) ≤ multiplierSlope m v w j := by
  have le : w^2 ≤ m^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have a := mul_nonneg (sub_nonneg.mpr le) (sq_nonneg w)
  have b := mul_le_mul_of_nonneg_right (abs_le.mp prod).1 (sub_nonneg.mpr le)
  have c := mul_le_mul_of_nonneg_right ratio (sq_nonneg w)
  unfold multiplierSlope saturated
  linarith only [a,b,c]

theorem multiplier_rate {v w : ℝ → ℝ} {j x : ℝ} (m : ℝ)
    (dv : HasDerivAt v (w x) x) (dw : HasDerivAt w j x) :
    HasDerivAt (fun y => v y * saturated m (w y)) (multiplierSlope m (v x) (w x) j) x := by
  apply (dv.mul ((dw.const_mul (3*m^2)).sub (dw.pow 3))).congr_deriv
  simp only [Pi.sub_apply,Pi.pow_apply,Nat.reduceSub,multiplierSlope,saturated]
  push_cast
  ring

theorem slope_average {v w j : ℝ → ℝ}
    (dv : ∀ x, HasDerivAt v (w x) x) (dw : ∀ x, HasDerivAt w (j x) x)
    (cj : Continuous j) (pv : Function.Periodic v period) (pw : Function.Periodic w period)
    {m B : ℝ} (mp : 0 < m) (ratio : 4*m^2 ≤ 3*B)
    (hw : ∀ x, |w x| ≤ m) (prod : ∀ x, |v x*j x| ≤ B) :
    2 * (∫ x in (0:ℝ)..period, w x ^ 2) ≤ period * B := by
  have cv := continuous_iff_continuousAt.mpr (fun x => (dv x).continuousAt)
  have cw := continuous_iff_continuousAt.mpr (fun x => (dw x).continuousAt)
  have c : Continuous (fun x => multiplierSlope m (v x) (w x) (j x)) := by
    unfold multiplierSlope saturated
    fun_prop
  have a : Continuous (fun x => 3*m^2*(2*w x^2-B)) := by fun_prop
  have le := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (a.intervalIntegrable ..) (c.intervalIntegrable ..)
    (fun x _ => multiplier_lower (hw x) (prod x) ratio)
  have e : v period = v 0 := by simpa using pv 0
  have q : w period = w 0 := by simpa using pw 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => multiplier_rate m (dv x) (dw x)) (c.intervalIntegrable ..),
    e,q,sub_self,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun x => 2*w x^2) by fun_prop).intervalIntegrable ..)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at le
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right le (by positivity))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.multiplier_lower
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.multiplier_rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.slope_average
