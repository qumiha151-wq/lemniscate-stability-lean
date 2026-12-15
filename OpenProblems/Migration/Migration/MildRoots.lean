import Migration.MildReference

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem tick_bounds :
    LabelTable.rows.all (fun q => decide (4096 ≤ LabelRate.ticks q ∧
      LabelRate.ticks q ≤ 300 * 4096)) = true := by decide +kernel

theorem root_range (i : ℕ) (hi : i ≤ 453) : 1 ≤ referenceRoot i ∧ referenceRoot i ≤ 300 := by
  let j : Fin 454 := ⟨453-i,by omega⟩
  have ok : 4096 ≤ LabelRate.ticks (LabelTable.row j) ∧
      LabelRate.ticks (LabelTable.row j) ≤ 300 * 4096 :=
    of_decide_eq_true (List.all_eq_true.mp tick_bounds _ (List.get_mem _ _))
  change 1 ≤ LabelRate.root j.val ∧ LabelRate.root j.val ≤ 300
  rw [LabelRate.root_ticks,LabelRate.sample_eq,le_div_iff₀ (by norm_num),
    div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast ok

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.root_range
