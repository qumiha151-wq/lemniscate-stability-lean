import Migration.HeightWeightPeak
import Migration.HeightWeightVariation
import Migration.VariationTop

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


def moment (α : ℝ) (Y : ℝ → ℂ) :=
  ∫ u in (0:ℝ)..PhysicalModes.period, Real.exp (α * (Y u).im) * speed Y u

def flux (α : ℝ) (Y : ℝ → ℂ) (W : ℝ → ℝ) :=
  ∫ u in (0:ℝ)..PhysicalModes.period,
    (α * Real.exp (α * (Y u).im) * (normal Y u).im -
      curvature Y u * Real.exp (α * (Y u).im)) * W u * speed Y u

theorem nonneg (α : ℝ) (Y : ℝ → ℂ) : 0 ≤ moment α Y :=
  intervalIntegral.integral_nonneg period_pos.le
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

theorem peak {α Q R : ℝ} {Y : ℝ → ℂ}
    (ha : 0 ≤ α) (sm : ContDiff ℝ ∞ Y) (per : Function.Periodic Y PhysicalModes.period)
    (hr : 0 < R) (un : ∀ x, speed Y x = R)
    (cap : 1/(PhysicalModes.period*R)+α/2 ≤ Q^2) (x : ℝ) :
    Real.exp (α * (Y x).im) ≤ Q^2 * moment α Y :=
  (peak_from_mass_half period_pos hr ha sm per un x).trans
    (mul_le_mul_of_nonneg_right cap (nonneg _ _))

theorem moment_rate (D : SmoothPeriodicImmersion (Ioi 0))
    (periods : D.period = PhysicalModes.period) (α : ℝ) {s : ℝ} (hs : 0<s) :
    HasDerivAt (fun a => moment α (D.position a)) (flux α (D.position s) (D.frameNormal s)) s := by
  have d (x : ℝ) : HasDerivAt (fun a => Real.exp (α*a)) (α*Real.exp (α*x)) x := by
    simpa only [mul_one,mul_comm] using ((hasDerivAt_id' x).const_mul α).exp
  have dc : Continuous (fun a => α*Real.exp (α*a)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have h := D.cutoffMass_gauged_hasDerivAt Complex.imCLM _ _ d dc hs
  unfold cutoffMass normalCutoffRate at h
  rw [periods] at h
  exact h

end HeightWeight

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeightWeight.peak
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeightWeight.moment_rate
