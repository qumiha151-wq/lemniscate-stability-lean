import Migration.CrossRawLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Source226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lowExactI10_28 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_28_norm : readNorm 128 10 lowExactI10_28=0 := by decide +kernel

def lowExactI10_29 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_29_norm : readNorm 128 10 lowExactI10_29=0 := by decide +kernel

def lowExactI10_30 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_30_norm : readNorm 128 10 lowExactI10_30=0 := by decide +kernel

def lowExactI10_31 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_31_norm : readNorm 128 10 lowExactI10_31=0 := by decide +kernel


end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
