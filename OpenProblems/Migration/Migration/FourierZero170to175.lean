import Migration.FourierBatch170to226
import Migration.FourierRegisteredSpectrum

namespace MigrationGeometry.NormalJacobi.Rounding.Input
open SourceBatch170to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem VerifiedZero.source170 : source170.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source171 : source171.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source172 : source172.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source173 : source173.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source174 : source174.arrays.realZero=true := by decide +kernel
theorem VerifiedZero.source175 : source175.arrays.realZero=true := by decide +kernel

theorem SourceBatch170to226.all_zero : sources.all (fun s=>s.arrays.realZero)=true := by
  change (source170.arrays.realZero && (source171.arrays.realZero && (source172.arrays.realZero &&
    (source173.arrays.realZero && (source174.arrays.realZero && (source175.arrays.realZero &&
    SourceBatch176to226.sources.all (fun s=>s.arrays.realZero)))))))=true
  rw [VerifiedZero.source170,VerifiedZero.source171,VerifiedZero.source172,VerifiedZero.source173,
    VerifiedZero.source174,VerifiedZero.source175,SourceBatch176to226.all_zero]
  rfl

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch170to226.all_zero
