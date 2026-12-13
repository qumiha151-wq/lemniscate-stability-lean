import Migration.HeightWeightMoment
import Migration.HeightWeightBound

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

open Flow
open Flow.SmoothPeriodicImmersion

namespace HeightWeight


theorem flux_bound {α K Q d R : ℝ} {Y : ℝ → ℂ} {W : ℝ → ℝ}
    (ha : 0 ≤ α) (hk : 0 ≤ K) (hq : 0 ≤ Q) (hd : 0 ≤ d)
    (sm : ContDiff ℝ ∞ Y) (per : Function.Periodic Y PhysicalModes.period)
    (reg : ∀ x, deriv Y x ≠ 0) (cw : Continuous W)
    (hr : 0 < R) (un : ∀ x, speed Y x = R)
    (cap : 1/(PhysicalModes.period*R)+α/2 ≤ Q^2)
    (curv : (∫ x in (0:ℝ)..PhysicalModes.period, curvature Y x ^ 2 * speed Y x) ≤ K^2)
    (cost : (∫ x in (0:ℝ)..PhysicalModes.period, W x ^ 2 * speed Y x) ≤ d^2) :
    flux α Y W ≤ (α*Q + K*Q^2)*d*moment α Y := by
  have c : Continuous (fun x => Real.exp (α * (Y x).im)) :=
    Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_im.comp sm.continuous))
  exact weight_bound period_pos ha hk hq hd c (speed_smooth sm reg).continuous cw
    (curvature_smooth sm reg).continuous (Complex.continuous_im.comp (normal_smooth sm reg).continuous)
    (fun _ => (Real.exp_pos _).le) (fun _ => (speed_pos reg _).le) (normal_im_le reg)
    curv cost (peak ha sm per hr un cap)

theorem start {α h R : ℝ} {Y : ℝ → ℂ}
    (ha : 0 ≤ α) (hr : 0 ≤ R) (un : ∀ x, speed Y x = R) (sm : Continuous Y)
    (hi : ∀ x, (Y x).im ≤ h) :
    moment α Y ≤ (PhysicalModes.period * R) * Real.exp (α*h) := by
  unfold moment
  simp only [un]
  have c : Continuous (fun x => Real.exp (α * (Y x).im) * R) :=
    (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_im.comp sm))).mul
      continuous_const
  have b := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le (c.intervalIntegrable ..)
    (continuous_const (y:=Real.exp (α*h)*R) |>.intervalIntegrable ..)
    (fun x _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hi x) ha)) hr)
  apply b.trans_eq
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

end HeightWeight

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeightWeight.flux_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeightWeight.start
