import Migration.FourierCertifiedCharacters
import Migration.FourierBatch176to226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source212 : SourceBatch200to226.source212.arrays.realZero=true := by decide +kernel
theorem source213 : SourceBatch200to226.source213.arrays.realZero=true := by decide +kernel
theorem source214 : SourceBatch200to226.source214.arrays.realZero=true := by decide +kernel
theorem source215 : SourceBatch200to226.source215.arrays.realZero=true := by decide +kernel
theorem source216 : SourceBatch200to226.source216.arrays.realZero=true := by decide +kernel
theorem source217 : SourceBatch200to226.source217.arrays.realZero=true := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero.source217
