import Migration.FourierBatch164to226
import Migration.FourierSpectrum170to226

namespace MigrationGeometry.NormalJacobi.Rounding.Input
open SourceBatch164to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem VerifiedZero.source164 : source164.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source165 : source165.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source166 : source166.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source167 : source167.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source168 : source168.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source169 : source169.arrays.realZero=true := by decide +kernel

theorem SourceBatch164to226.all_zero : sources.all (fun s=>s.arrays.realZero)=true := by
  change (source164.arrays.realZero && (source165.arrays.realZero && (source166.arrays.realZero && (source167.arrays.realZero && (source168.arrays.realZero && (source169.arrays.realZero && SourceBatch170to226.sources.all (fun s=>s.arrays.realZero)))))))=true
  rw [VerifiedZero.source164,VerifiedZero.source165,VerifiedZero.source166,VerifiedZero.source167,VerifiedZero.source168,VerifiedZero.source169,SourceBatch170to226.all_zero]
  rfl

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch164to226.all_zero
