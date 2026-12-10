import Migration.FourierCertifiedCharacters
import Migration.FourierBatch176to226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source176 : SourceBatch176to226.source176.arrays.realZero=true := by decide +kernel
theorem source177 : SourceBatch176to226.source177.arrays.realZero=true := by decide +kernel
theorem source178 : SourceBatch176to226.source178.arrays.realZero=true := by decide +kernel
theorem source179 : SourceBatch176to226.source179.arrays.realZero=true := by decide +kernel
theorem source180 : SourceBatch176to226.source180.arrays.realZero=true := by decide +kernel
theorem source181 : SourceBatch176to226.source181.arrays.realZero=true := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero.source181
