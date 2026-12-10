import Migration.FourierCross225Pointwise
import Migration.FourierZeroCoverage176to226

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source224
open FourierWitness CrossRaw
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cross_box : SourceBatch200to226.source224.crossBox 4 111 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> decide +kernel

theorem cross_integer : let z:=SourceBatch200to226.source224.crossInput 128 445 4 111
    40*F^2*(norm 128 13 z.1+norm 128 13 z.2)=certifiedRow.normX := by decide +kernel

theorem cross_weight_exact : (40*(F:ℝ)^2)*weight SourceBatch200to226.source224.crossPoly=(certifiedRow.normX:ℝ) := by
  have size := SourceBatch200to226.source224.cross_size 128 (by decide +kernel)
  rw [SourceBatch200to226.source224.cross_digits 128 445 4 111 13 (by decide) cross_box (by decide) (by decide) (by decide) size]
  exact_mod_cast cross_integer

theorem raw_cross_bound (t x : ℝ) :
    let s:=SourceBatch200to226.source224
    let v:=fun k=>(s.arrays.value k t x).actual
    |riccati01 (v .db) (v .c) (v .b) (v .a)| ≤
      (s.row.normX:ℝ)/(40*(F:ℝ)^4)+(s.row.errorX:ℝ)/(40*(s.row.denominator:ℝ)^4) :=
  SourceBatch200to226.source224.cross_actual_bound VerifiedZero.source224 cross_weight_exact t x

end MigrationGeometry.NormalJacobi.Rounding.Input.Source224
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source224.raw_cross_bound
