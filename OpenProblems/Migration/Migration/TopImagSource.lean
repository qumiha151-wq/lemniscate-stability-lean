import Migration.TopImagJoin
import Migration.TopVField
import Migration.TopWField
import Migration.TopJField
import Migration.TopDCField
import Migration.TopBField

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Source226

theorem topImag_bias_words : (topConcrete.2 + (bias 192 16 : ℤ)).toNat = topImagWords16_0 := by
  change ((topValue F (place 192 7878) (fieldPack 192 777 10 108 vSpec Source226.angle) (fieldPack 192 777 10 108 wSpec Source226.angle) (fieldPack 192 777 10 108 jSpec Source226.angle) (fieldPack 192 777 10 108 dcSpec Source226.witnessC) (fieldPack 192 777 10 108 bSpec Source226.witnessB)).2 + (bias 192 16 : ℤ)).toNat = _
  rw [topVPack, topWPack, topJPack, topDCPack, topBPack]
  decide +kernel

#print axioms topImag_bias_words

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
