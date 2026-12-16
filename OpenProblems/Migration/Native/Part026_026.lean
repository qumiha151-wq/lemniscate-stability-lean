import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P026
def rawL : Nat := angleNat% "packed/p026/l.bin"
def rawR : Nat := angleNat% "packed/p026/r.bin"
def rawQ : Nat := angleNat% "packed/p026/q.bin"
def rawB : Nat := angleNat% "packed/p026/b.bin"
def rawP : Nat := angleNat% "packed/p026/p.bin"
def rawMu : Nat := angleNat% "packed/p026/mu.bin"

def trial := piece 2239 48 2152 2160 2861849 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨7404198406447737414866842925863185976124789450475665550893622594050222392239631377882339550610304,152385294711944394152201373854548842519784207524725827770939862603247228895941191047718320824050164027488,144042393662524288619575809429781074196052170554172817778515625007887346361694895483316191865554141236939849596928⟩
theorem actual : trial.Checks (limits.errors 703 2239) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P026

end MigrationWitness
