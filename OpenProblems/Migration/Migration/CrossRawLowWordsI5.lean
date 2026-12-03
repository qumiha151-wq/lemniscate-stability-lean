import Migration.CrossRawLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Source226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lowExactI10_20 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_20_norm : readNorm 128 10 lowExactI10_20=0 := by decide +kernel

def lowExactI10_21 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_21_norm : readNorm 128 10 lowExactI10_21=0 := by decide +kernel

def lowExactI10_22 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_22_norm : readNorm 128 10 lowExactI10_22=0 := by decide +kernel

def lowExactI10_23 : ℕ := ((radixInt% 128 "")+(bias 128 10:ℤ)).toNat
theorem lowExactI10_23_norm : readNorm 128 10 lowExactI10_23=0 := by decide +kernel


end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
