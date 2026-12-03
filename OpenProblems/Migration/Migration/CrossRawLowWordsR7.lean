import Migration.CrossRawLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Source226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lowExactR10_28 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactR10_28_norm : readNorm 128 10 lowExactR10_28=0 := by decide +kernel

def lowExactR10_29 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactR10_29_norm : readNorm 128 10 lowExactR10_29=0 := by decide +kernel

def lowExactR10_30 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactR10_30_norm : readNorm 128 10 lowExactR10_30=0 := by decide +kernel

def lowExactR10_31 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactR10_31_norm : readNorm 128 10 lowExactR10_31=0 := by decide +kernel


end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
