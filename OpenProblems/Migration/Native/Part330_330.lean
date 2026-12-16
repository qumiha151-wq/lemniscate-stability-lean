import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P330
def rawL : Nat := angleNat% "packed/p330/l.bin"
def rawR : Nat := angleNat% "packed/p330/r.bin"
def rawQ : Nat := angleNat% "packed/p330/q.bin"
def rawB : Nat := angleNat% "packed/p330/b.bin"
def rawP : Nat := angleNat% "packed/p330/p.bin"
def rawMu : Nat := angleNat% "packed/p330/mu.bin"

def trial := piece 319 24 305 304 2188499927 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3624753406810453795127307275989587681507973657963211610830080535641709615323945807445423066280756661286094951321644288,1432519331908271430821993892427619046133667485842464202413865439225575745844737118724011205889604251232008417787508571997248,1242567864389491490591287032038593783551442438810414526834339295952289720863925729812686238950780399173682517238549402205981540949960960⟩
theorem actual : trial.Checks (limits.errors 703 319) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P330

end MigrationWitness
