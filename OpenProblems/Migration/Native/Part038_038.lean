import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P038
def rawL : Nat := angleNat% "packed/p038/l.bin"
def rawR : Nat := angleNat% "packed/p038/r.bin"
def rawQ : Nat := angleNat% "packed/p038/q.bin"
def rawB : Nat := angleNat% "packed/p038/b.bin"
def rawP : Nat := angleNat% "packed/p038/p.bin"
def rawMu : Nat := angleNat% "packed/p038/mu.bin"

def trial := piece 2215 42 2117 2111 4867760 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨14811120929096611286166201212925939964157463184556649577616504865153421895694199772347507720058624,283451850121013142553344438292789072764640428839159569537214543381293154568898344841330869530403955953952,1926431012483420967273946623927953933187089172237490843409593852361352655606255419602400095560648544745228333699072⟩
theorem actual : trial.Checks (limits.errors 703 2215) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P038

end MigrationWitness
