import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P059
def rawL : Nat := angleNat% "packed/p059/l.bin"
def rawR : Nat := angleNat% "packed/p059/r.bin"
def rawQ : Nat := angleNat% "packed/p059/q.bin"
def rawB : Nat := angleNat% "packed/p059/b.bin"
def rawP : Nat := angleNat% "packed/p059/p.bin"
def rawMu : Nat := angleNat% "packed/p059/mu.bin"

def trial := piece 2007 38 1900 1872 8518805 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨134708614064252449515168954342855910537787809319172983053345754050294613216232581706167016534487808,2049961425999258415597223904210745394476812785587666870158568428734862364921584038300819163806653909206848,121777047047612522227544608482597246234500635740638601207207734896413905275963107370553150193948841833809423784773632⟩
theorem actual : trial.Checks (limits.errors 703 2007) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P059

end MigrationWitness
