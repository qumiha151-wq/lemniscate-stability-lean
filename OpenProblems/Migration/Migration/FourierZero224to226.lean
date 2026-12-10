import Migration.FourierCertifiedCharacters
import Migration.FourierBatch176to226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source224 : SourceBatch200to226.source224.arrays.realZero=true := by decide +kernel
theorem source225 : SourceBatch200to226.source225.arrays.realZero=true := by decide +kernel
theorem source226 : SourceBatch200to226.source226.arrays.realZero=true := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero.source226
