import Migration.CrossRawLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Source226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lowExactI10_24 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_24_norm : readNorm 128 10 lowExactI10_24=0 := by decide +kernel

def lowExactI10_25 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_25_norm : readNorm 128 10 lowExactI10_25=0 := by decide +kernel

def lowExactI10_26 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_26_norm : readNorm 128 10 lowExactI10_26=0 := by decide +kernel

def lowExactI10_27 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_27_norm : readNorm 128 10 lowExactI10_27=0 := by decide +kernel


end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
