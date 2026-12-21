import Migration.Carrier.FreeFromSlices
import PenalizedMigration.ChargeMotion

/-! # The penalized equation in physical time and its exact coefficient scaling -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}

def speed (γ : ℝ) (X : ℝ → ℂ) (x : ℝ) := -(Flow.force X x - γ * Flow.curvature X x)

theorem zero : speed 0 = freeSpeed := by
  funext X x
  rw [speed,zero_mul,sub_zero,freeSpeed]

theorem physical_iff : Physical R γ F ↔ Evolution (speed γ) R F := by
  constructor
  · intro h
    exact ⟨h.pos,h.smooth,fun _ t => (h.slices _ t).1,fun _ t => (h.slices _ t).2.2,h.law⟩
  intro h
  exact ⟨h.pos,h.smooth.continuousOn,h.smooth,
    fun _ t => ⟨h.per _ t,trace h.smooth t,h.regular _ t⟩,h.law⟩

theorem free_iff : Physical R 0 F ↔ Evolution freeSpeed R F := by rw [physical_iff,zero]

theorem covariant (S : Similarity) (γ : ℝ) :
    S.Covariant (speed (S.scale^2*γ)) (speed γ) := by
  intro X x
  rw [speed,speed,Similarity.force,Similarity.curvature]
  have k := S.pos
  field_simp

theorem physical_scale (S : Similarity) (d : Physical R (S.scale^2*γ) F) :
    Physical (S.scale^4*R) γ (S.transport F) :=
  physical_iff.mpr (S.transform (physical_iff.mp d) (covariant S γ))

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.physical_iff
#print axioms MigrationGeometry.Carrier.Gap.Penalty.physical_scale
