import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P027
def rawL : Nat := angleNat% "packed/p027/l.bin"
def rawR : Nat := angleNat% "packed/p027/r.bin"
def rawQ : Nat := angleNat% "packed/p027/q.bin"
def rawB : Nat := angleNat% "packed/p027/b.bin"
def rawP : Nat := angleNat% "packed/p027/p.bin"
def rawMu : Nat := angleNat% "packed/p027/mu.bin"

def trial := piece 2255 48 2160 2155 3063768 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4210964034139417460233044270888895064336136682473828558435858752269405872265237006969648321566080,87187797928052769656266673203594086664160064950826468546628490574180034022080063685203349800804668709952,240590982593918871840604665387419412981519068245826348972806038406077637369619798424730184171518490878244709281792⟩
theorem actual : trial.Checks (limits.errors 703 2255) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P027

end MigrationWitness
