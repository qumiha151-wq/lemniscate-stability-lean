import Migration.FourierFastWeight
import Migration.FourierCross225Pointwise
import Migration.FourierZeroCoverage176to226

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source204
open FourierWitness CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cross_box : SourceBatch200to226.source204.crossBox 4 219 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> decide +kernel

theorem cross_integer : let z:=SourceBatch200to226.source204.crossInput 128 877 4 219
    40*F^2*(fastNorm 128 14 z.1+fastNorm 128 14 z.2)=certifiedRow.normX := by decide +kernel

theorem cross_weight_exact : (40*(F:ℝ)^2)*weight SourceBatch200to226.source204.crossPoly=(certifiedRow.normX:ℝ) := by
  have size := SourceBatch200to226.source204.cross_size 128 (by decide +kernel)
  have slow:=SourceBatch200to226.source204.cross_digits 128 877 4 219 14 (by decide) cross_box (by decide) (by decide) (by decide) size
  rw [weight_using_masks 128 14 _ _ (by decide) slow size]
  exact_mod_cast cross_integer

theorem raw_cross_bound (t x : ℝ) :
    let s:=SourceBatch200to226.source204
    let v:=fun k=>(s.arrays.value k t x).actual
    |riccati01 (v .db) (v .c) (v .b) (v .a)| ≤
      (s.row.normX:ℝ)/(40*(F:ℝ)^4)+(s.row.errorX:ℝ)/(40*(s.row.denominator:ℝ)^4) :=
  SourceBatch200to226.source204.cross_actual_bound VerifiedZero.source204 cross_weight_exact t x

end MigrationGeometry.NormalJacobi.Rounding.Input.Source204
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source204.raw_cross_bound
