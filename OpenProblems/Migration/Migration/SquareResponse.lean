import Migration.ResponseAngular
import Migration.ResponseGrowth

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
open Flow Flow.SmoothPeriodicImmersion
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}

/-- At each positive observation time the corrected response is the normal
component of a smooth family with the same spatial period. -/
theorem response_slice (p : Evolution γ r f B A) (s c : ℝ) {u : ℝ} (hu : 0 < u) :
    ContDiff ℝ ∞ (response B c s u) ∧
      Function.Periodic (response B c s u) PhysicalModes.period := by
  obtain ⟨C,sm,_,_,per,eq⟩ := p.response_family s c (half_pos hu)
  have h : u ∈ Ioi (u/2) := half_lt_self hu
  let D := materialLaunchSlice C isOpen_univ sm h PhysicalModes.period_pos
    (fun a _ => per a u h)
  rw [←(eq u h).2.2]
  exact ⟨D.frameNormal_smooth (mem_univ s), D.frameNormal_periodic (mem_univ s)⟩

theorem response_variation_nonneg (B : Members) (c s u : ℝ) : 0 ≤ mass B c s u :=
  intervalIntegral.integral_nonneg PhysicalModes.period_pos.le
    (fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.response_slice
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.response_variation_nonneg
