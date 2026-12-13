import Migration.ScalarLift
import Migration.ScalarShape
import Migration.ScalarCap
import Migration.ScalarAllowance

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


open Twin

/-- One normalized angular test. The coefficient is rational and known
before the trajectory, radius, or center have been integrated. -/
def Source (p : AngularPiece) (j : ℕ) :=
  p.S * ((row j).E.cap ^ 3 * ∫ s in (0:ℝ)..p.S, p.localMass s) ≤
    (5/4)^2 * (period * Panel.load (453-j)^2)

variable {F : ℕ → AngularPiece}

theorem AllPass.upper (h : AllPass F) {j : ℕ} (hj : j ≤ 453)
    {s : ℝ} (hs : s ∈ Icc 0 (F j).S) :
    (F j).radius (right F 453 j) s ≤ (row j).E.cap := by
  apply radius_le_cap _ (row_peak hj)
  linarith only [(abs_le.mp (h.log_estimate hj hs)).2,(F j).pull_le_peak (row j).E hs]

theorem AllPass.source (h : AllPass F) {j : ℕ} (hj : j ≤ 453) (src : (F j).Source j) :
    (panels F 453 j).integralMass ≤ (5/4)^2 * (period * Panel.load (453-j)^2) := by
  let p := F j
  let d := right F 453 j
  have ident (s : ℝ) : (panels F 453 j).loadMass s = p.radius d s ^ 3 * p.localMass s :=
    p.mass_identity d _ _ s
  apply le_trans _ src
  rw [Panel.integralMass]
  simp_rw [ident]
  apply mul_le_mul_of_nonneg_left _ p.size.le
  rw [← intervalIntegral.integral_const_mul]
  have c : ContinuousOn (fun s => p.radius d s ^ 3 * p.localMass s) (Icc 0 p.S) :=
    ((p.smooth_radius d).continuous.pow 3).continuousOn.mul p.mass_continuous
  have v : ContinuousOn (fun s => (row j).E.cap ^ 3 * p.localMass s) (Icc 0 p.S) :=
    continuousOn_const.mul p.mass_continuous
  apply intervalIntegral.integral_mono_on p.size.le (c.intervalIntegrable_of_Icc p.size.le)
    (v.intervalIntegrable_of_Icc p.size.le)
  intro s hs
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p.radius_pos d s).le (h.upper hj hs) 3)
    (p.mass_nonneg s)

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.upper
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.source
