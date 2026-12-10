import Migration.FourierCertifiedCharacters
import Migration.FourierBatch176to226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source200 : SourceBatch200to226.source200.arrays.realZero=true := by decide +kernel
theorem source201 : SourceBatch200to226.source201.arrays.realZero=true := by decide +kernel
theorem source202 : SourceBatch200to226.source202.arrays.realZero=true := by decide +kernel
theorem source203 : SourceBatch200to226.source203.arrays.realZero=true := by decide +kernel
theorem source204 : SourceBatch200to226.source204.arrays.realZero=true := by decide +kernel
theorem source205 : SourceBatch200to226.source205.arrays.realZero=true := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero.source205
