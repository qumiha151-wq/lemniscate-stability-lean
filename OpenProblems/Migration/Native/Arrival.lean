import Migration.AssemblyEnds
import Gates

namespace MigrationWitness
open MigrationGeometry.RestartDuhamel
open ExactInitial.Packed AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest Wire
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def errorTable := row 100 (angleNat% "ends/error.bin") 0

theorem boundary : Assembly.Endpoints E454 E000 :=
  Assembly.endpoints (q:=errorTable) (by decide +kernel)

#print axioms boundary
end MigrationWitness
