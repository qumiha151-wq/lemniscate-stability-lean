import PenalizedMigration.Carrier.GaugePersistence

/-! # From one smooth equal-speed free example to simultaneous migration for any bounded penalty interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open GeometricRate
variable {J : Set ℝ} {D : Flow.SmoothPeriodicImmersion J} {a b t : ℝ}

open Gap Gap.Penalty Repeat

theorem Gauge.local_penalty (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (j : a < b)
    {B : ℝ} {v : ℂ} (d : ‖v‖ = 1) (e : Embedded (D.position a))
    (g : B * length (D.position a) < gap v (D.position a) (D.position b)) :
    ∃ r δ, 0 < δ ∧ Local (b-a) v r B δ (D.position a) := by
  have c := (Flow.joint_smooth_space_slice (f := D.position) D.joint_smooth i).continuous
  exact Gap.Penalty.from_gap d e c g (p.approximation u i j)

theorem Gauge.crossing (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (j : a < b)
    {B Γ : ℝ} {v : ℂ} (d : ‖v‖ = 1) (e : Embedded (D.position a))
    (g : B * length (D.position a) < gap v (D.position a) (D.position b))
    (k : 0 ≤ B) (f : 0 ≤ Γ) : Crossing Γ B := by
  obtain ⟨_,_,h,w⟩ := p.local_penalty u i j d e g
  exact w.crossing h k f

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.local_penalty
#print axioms MigrationGeometry.Carrier.Winding.Gauge.crossing
