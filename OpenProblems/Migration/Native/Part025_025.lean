import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P025
def rawL : Nat := angleNat% "packed/p025/l.bin"
def rawR : Nat := angleNat% "packed/p025/r.bin"
def rawQ : Nat := angleNat% "packed/p025/q.bin"
def rawB : Nat := angleNat% "packed/p025/b.bin"
def rawP : Nat := angleNat% "packed/p025/p.bin"
def rawMu : Nat := angleNat% "packed/p025/mu.bin"

def trial := piece 2231 48 2141 2152 2479795 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6823458686903494607546019667143340109030390222264142447678238572440843280287165369181238516510080,139653101436584868612611089346238852031860543501220041119523561220096937083748870260857802834590201907840,124720927259767616014052125023311594349031624969122619866723262816849329997322039952789712486018214154281607467008⟩
theorem actual : trial.Checks (limits.errors 703 2231) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P025

end MigrationWitness
