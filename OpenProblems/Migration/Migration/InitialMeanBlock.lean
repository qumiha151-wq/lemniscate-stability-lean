import Migration.InitialMeanExpr

namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Table

/-- Decode two fixed-width signed integer streams into the coefficients
of a polynomial block. A balanced split avoids linear recursion depth. -/
def decode (bits:ℕ) : ℕ→ℕ→ℕ→Table
  | 0,r,i=>.entry (Int.ofNat r-(2:ℤ)^(bits-1)) (Int.ofNat i-(2:ℤ)^(bits-1))
  | d+1,r,i=>
    let length:=2^d
    let shift:=bits*length
    let mask:=(1<<<shift)-1
    .join length (decode bits d (r &&& mask) (i &&& mask))
      (decode bits d (r >>> shift) (i >>> shift))

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Table
