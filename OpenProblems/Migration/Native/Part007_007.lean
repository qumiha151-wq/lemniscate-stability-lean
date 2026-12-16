import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P007
def rawL : Nat := angleNat% "packed/p007/l.bin"
def rawR : Nat := angleNat% "packed/p007/r.bin"
def rawQ : Nat := angleNat% "packed/p007/q.bin"
def rawB : Nat := angleNat% "packed/p007/b.bin"
def rawP : Nat := angleNat% "packed/p007/p.bin"
def rawMu : Nat := angleNat% "packed/p007/mu.bin"

def trial := piece 2039 48 1973 2020 139150 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨17340267687078771544916532657529600922317626794846931262242277896299605891577227341338157248948096,277109189260231241360723062229286401353739020994274358859614101284279911563628968089940472723820143231200,1683361424057605474526203299744393002162260189511849819539684816748519462251722695920350294798260540876620871680⟩
theorem actual : trial.Checks (limits.errors 703 2039) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P007

end MigrationWitness
