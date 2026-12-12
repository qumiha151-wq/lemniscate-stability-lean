import Migration.FourierTimeBuckets

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

def shiftCoordinate (b S T j : ℕ) (v : ℤ) :=
  (v <<< (b*((T+j)*S)))+if j=0 then 0 else (v <<< (b*((T-j)*S)))
def shiftTemporal (b S T j : ℕ) (v : ℤ×ℤ) :=
  (shiftCoordinate b S T j v.1,shiftCoordinate b S T j v.2)

theorem temporal_shift (b S T j : ℕ) (v : ℤ×ℤ) :
    temporal b S T j v=shiftTemporal b S T j v := by
  by_cases h : j=0 <;> simp [temporal,shiftTemporal,shiftCoordinate,place,h,Int.shiftLeft_eq,
    Nat.shiftLeft_eq,mul_comm,mul_add]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.temporal_shift
