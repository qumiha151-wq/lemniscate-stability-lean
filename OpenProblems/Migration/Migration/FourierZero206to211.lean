import Migration.FourierCertifiedCharacters
import Migration.FourierBatch176to226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source206 : SourceBatch200to226.source206.arrays.realZero=true := by decide +kernel
theorem source207 : SourceBatch200to226.source207.arrays.realZero=true := by decide +kernel
theorem source208 : SourceBatch200to226.source208.arrays.realZero=true := by decide +kernel
theorem source209 : SourceBatch200to226.source209.arrays.realZero=true := by decide +kernel
theorem source210 : SourceBatch200to226.source210.arrays.realZero=true := by decide +kernel
theorem source211 : SourceBatch200to226.source211.arrays.realZero=true := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.VerifiedZero.source211
