import Migration.CrossRawLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Source226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lowExactR10_24 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactR10_24_norm : readNorm 128 10 lowExactR10_24=0 := by decide +kernel

def lowExactR10_25 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactR10_25_norm : readNorm 128 10 lowExactR10_25=0 := by decide +kernel

def lowExactR10_26 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactR10_26_norm : readNorm 128 10 lowExactR10_26=0 := by decide +kernel

def lowExactR10_27 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactR10_27_norm : readNorm 128 10 lowExactR10_27=0 := by decide +kernel


end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
