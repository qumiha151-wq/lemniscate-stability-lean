import Migration.FourierEarly000UnitV4
import Migration.FourierEarly000UnitW2
import Migration.FourierEarly000UnitH2
import Migration.FourierEarly000Spectrum

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw
set_option maxHeartbeats 0
set_option Elab.async false

def composed := add (gaussianScale coeff.quartic vFourth)
  (add (shiftPair (2*(320*(10*29577+3697))) (add (gaussianScale coeff.gradient wSquare)
    (gaussianScale coeff.witness hSquare))) ((-(coeff.constant:ℤ)) <<< (4*(320*(10*29577+3697))),0))
theorem composed_eq : residualWord=composed := by
  unfold residualWord Coeff.shiftWord composed
  rw [vCachedEq,wCachedEq,hCachedEq,vSquareEq,wSquareEq,hSquareEq,vFourthEq]

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
