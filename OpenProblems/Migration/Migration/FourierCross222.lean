import Migration.FourierCross225Pointwise
import Migration.FourierZeroCoverage176to226

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source222
open FourierWitness CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cross_box : SourceBatch200to226.source222.crossBox 4 130 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> decide +kernel

theorem cross_integer : let z:=SourceBatch200to226.source222.crossInput 128 521 4 130
    40*F^2*(norm 128 14 z.1+norm 128 14 z.2)=certifiedRow.normX := by decide +kernel

theorem cross_weight_exact : (40*(F:ℝ)^2)*weight SourceBatch200to226.source222.crossPoly=(certifiedRow.normX:ℝ) := by
  have size := SourceBatch200to226.source222.cross_size 128 (by decide +kernel)
  rw [SourceBatch200to226.source222.cross_digits 128 521 4 130 14 (by decide) cross_box (by decide) (by decide) (by decide) size]
  exact_mod_cast cross_integer

theorem raw_cross_bound (t x : ℝ) :
    let s:=SourceBatch200to226.source222
    let v:=fun k=>(s.arrays.value k t x).actual
    |riccati01 (v .db) (v .c) (v .b) (v .a)| ≤
      (s.row.normX:ℝ)/(40*(F:ℝ)^4)+(s.row.errorX:ℝ)/(40*(s.row.denominator:ℝ)^4) :=
  SourceBatch200to226.source222.cross_actual_bound VerifiedZero.source222 cross_weight_exact t x

end MigrationGeometry.NormalJacobi.Rounding.Input.Source222
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source222.raw_cross_bound
