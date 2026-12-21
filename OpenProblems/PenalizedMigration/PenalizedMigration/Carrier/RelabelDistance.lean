import PenalizedMigration.Carrier.MatchedPositions

/-! # Two-sided image control under arbitrary surjective reparametrization -/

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

theorem image_distance {X Y : ℝ → ℂ} {Z : ℝ → ℝ} {ε : ℝ}
    (f : Function.Periodic X period)
    (u : Function.Periodic (X ∘ Z) period) (j : Function.Surjective Z)
    (k : ∀ x ∈ cell, dist (X x) (Y x) < ε) :
    Gap.Near (X ∘ Z) Y ε ∧ Gap.Near Y (X ∘ Z) ε := by
  constructor
  · intro x _
    obtain ⟨y,d,v⟩ := f.exists_mem_Ico PhysicalModes.period_pos (Z x) 0
    rw [zero_add] at d
    have i : y ∈ cell := Ico_subset_Icc_self d
    refine ⟨y,i,?_⟩
    rw [Function.comp_apply,v]
    exact (k y i).le
  intro x i
  obtain ⟨y,e⟩ := j x
  obtain ⟨z,d,v⟩ := u.exists_mem_Ico PhysicalModes.period_pos y 0
  rw [zero_add] at d
  refine ⟨z,Ico_subset_Icc_self d,?_⟩
  rw [← v,Function.comp_apply,e,dist_comm]
  exact (k x i).le

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.image_distance
