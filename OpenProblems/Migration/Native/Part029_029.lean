import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P029
def rawL : Nat := angleNat% "packed/p029/l.bin"
def rawR : Nat := angleNat% "packed/p029/r.bin"
def rawQ : Nat := angleNat% "packed/p029/q.bin"
def rawB : Nat := angleNat% "packed/p029/b.bin"
def rawP : Nat := angleNat% "packed/p029/p.bin"
def rawMu : Nat := angleNat% "packed/p029/mu.bin"

def trial := piece 2255 48 2158 2159 3446868 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6283328775670799855452475257041836952447829997512599973419723156670733831198002105866836195723008,129664031165068986927443470995568198517732079946760690571388875629775787590587389392159652190152261523200,387558818006209865954165155907764846529565847026735208091594101649383418016576867687972100849359866271695256934400⟩
theorem actual : trial.Checks (limits.errors 703 2255) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P029

end MigrationWitness
