import Migration.CrossRawLowFieldV
import Migration.CrossRawLowFieldDa
import Migration.CrossRawLowFieldB
import Migration.CrossRawLowFieldA
import Migration.CrossRawLowWordsRJoin

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Source226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem lowR_bias_matches : (lowConcrete.1+(bias 128 15:ℤ)).toNat=lowExactR15_0 := by
  change ((lowValue F (place 128 4438) (fieldPack 128 433 10 108 vSpec angle)
    (fieldPack 128 433 10 108 daSpec witnessA) (fieldPack 128 433 10 108 bSpec witnessB)
    (fieldPack 128 433 10 108 aSpec witnessA)).1 + (bias 128 15 : ℤ)).toNat=_
  rw [v_field_number,da_field_number,b_field_number,a_field_number]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
