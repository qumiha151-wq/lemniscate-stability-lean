import Migration.LabelBend
import Migration.LabelFrame
import Migration.LabelMean
import Migration.LabelPrimitive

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


variable {Y : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {g : ℝ → ℂ} {f : ℝ → ℝ → ℝ}
  {r : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

theorem centre_avg (f : ℝ → ℝ → ℝ) (s : ℝ) :
    (period:ℂ) * centreDir f s = ∫ x in (0:ℝ)..period, direction (f s x) := by
  have nz : (period:ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
  rw [centreDir, mul_inv_cancel_left₀ nz]

theorem Frame.radius (p : Frame Y ρ (centreDir f) f r L) (s : ℝ) :
    r s ≤ ρ s * (1-‖centreDir f s‖^2/2) := by
  have cf : Continuous (f s) := p.sf.continuous.comp (continuous_const.prodMk continuous_id)
  apply le_of_mul_le_mul_right _ period_pos
  rw [p.length]
  unfold projectedSpeed
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (mean_factor cf (centre_avg f s)) (p.hr s).le).trans_eq
    (by ring)

theorem Frame.radius_le (p : Frame Y ρ (centreDir f) f r L) (s : ℝ) : r s ≤ ρ s :=
  (p.radius s).trans (mul_le_of_le_one_right (p.hr s).le (by linarith [sq_nonneg ‖centreDir f s‖]))

theorem Frame.bend (p : Frame Y ρ g f r L) {s : ℝ}
    (bound : jetEn 1 (f s) ≤ 400^2 * (ρ s * (1-‖g s‖)^3)) :
    jetEn 1 (liftedPhase g f L s) ≤ 400^2 * r s := by
  have sf : ContDiff ℝ ∞ (f s) := p.sf.comp (contDiff_const.prodMk contDiff_id)
  have sl : ContDiff ℝ ∞ (L s) := p.smooth.comp (contDiff_const.prodMk contDiff_id)
  have last : L s period = period := by simpa only [zero_add,p.zero] using p.shift s 0
  apply le_of_mul_le_mul_left _ (mul_pos (p.hr s) (pow_pos (sub_pos.mpr (p.small s)) 3))
  exact (projected_energy sf sl (p.pos s) (p.hr s) le_rfl (p.small s)
    (p.zero s) last (p.slope s)).trans ((mul_le_mul_of_nonneg_left bound (p.pos s).le).trans_eq
      (by ring))

theorem bend_from_slope {q : ℝ → ℝ} {V e ρ : ℝ} {z : ℂ} (sf : ContDiff ℝ ∞ q)
    (slope : ∀ x ∈ Icc 0 period, |deriv q x| ≤ V)
    (pos : 0 < ρ) (small : ‖z‖ ≤ e) (cut : e < 1)
    (budget : period * V^2 ≤ 400^2 * (ρ * (1-e)^3)) :
    jetEn 1 q ≤ 400^2 * (ρ * (1-‖z‖)^3) := by
  refine (phase_energy_bound sf slope).trans (budget.trans ?_)
  have := sub_pos.mpr cut
  gcongr

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.centre_avg
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.radius
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.radius_le
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.bend
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.bend_from_slope
