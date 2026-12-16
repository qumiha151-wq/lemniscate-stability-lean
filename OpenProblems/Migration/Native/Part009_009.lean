import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P009
def rawL : Nat := angleNat% "packed/p009/l.bin"
def rawR : Nat := angleNat% "packed/p009/r.bin"
def rawQ : Nat := angleNat% "packed/p009/q.bin"
def rawB : Nat := angleNat% "packed/p009/b.bin"
def rawP : Nat := angleNat% "packed/p009/p.bin"
def rawMu : Nat := angleNat% "packed/p009/mu.bin"

def trial := piece 2135 48 2040 2072 191720 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1908800218610365580111555036908091223497491806745168245716702470366087008944398553070143872997888,36866627000926232829992596892234355947670945762579127585771393997183739386693978395462008993175744347456,2322840531908316485056232131703356518807416529750481301901216507862952682266825945194446967443848783097204027392⟩
theorem actual : trial.Checks (limits.errors 703 2135) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P009

end MigrationWitness
