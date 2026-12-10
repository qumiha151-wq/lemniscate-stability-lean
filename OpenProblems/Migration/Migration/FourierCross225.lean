import Migration.FourierPackedCrossSource
import Migration.FourierBatch200to226

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source225
open FourierWitness CrossRaw SourceBatch200to226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cross_box : source225.crossBox 4 109 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> decide +kernel

theorem cross_integer : let z:=source225.crossInput 128 437 4 109
    40*F^2*(norm 128 13 z.1+norm 128 13 z.2)=certifiedRow.normX := by decide +kernel

theorem cross_weight_exact : (40*(F:ℝ)^2)*weight source225.crossPoly=(certifiedRow.normX:ℝ) := by
  have size := source225.cross_size 128 (by decide +kernel)
  rw [source225.cross_digits 128 437 4 109 13 (by decide) cross_box (by decide) (by decide) (by decide) size]
  exact_mod_cast cross_integer

end MigrationGeometry.NormalJacobi.Rounding.Input.Source225
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source225.cross_weight_exact
