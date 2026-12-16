import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P075
def rawL : Nat := angleNat% "packed/p075/l.bin"
def rawR : Nat := angleNat% "packed/p075/r.bin"
def rawQ : Nat := angleNat% "packed/p075/q.bin"
def rawB : Nat := angleNat% "packed/p075/b.bin"
def rawP : Nat := angleNat% "packed/p075/p.bin"
def rawMu : Nat := angleNat% "packed/p075/mu.bin"

def trial := piece 1639 38 1615 1615 13329416 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨539864247367613372293378012359178685842352106106255075834548265695465810497918264761693860599329141888,5911112805598102442893483989338440651430061960323808493278694634668467602318466833279723218289297701209383264,1257013183382140532528504348466935542363681567599565727294408012350539008867468732224188852784605304179296992307318784⟩
theorem actual : trial.Checks (limits.errors 703 1639) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P075

namespace P074
def rawL : Nat := angleNat% "packed/p074/l.bin"
def rawR : Nat := angleNat% "packed/p074/r.bin"
def rawQ : Nat := angleNat% "packed/p074/q.bin"
def rawB : Nat := angleNat% "packed/p074/b.bin"
def rawP : Nat := angleNat% "packed/p074/p.bin"
def rawMu : Nat := angleNat% "packed/p074/mu.bin"

def trial := piece 1647 38 1618 1615 12940261 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨327873051080348861256157501239896363287782087547562971442461510352055689537878897194966080202914214912,3617454782721267043470442876582371782866756159905766870554090585914196822327138580410347643026297584120491584,1245209913726295619378733864341723452834679352018374025752998213293885787165293303601032018611682382030346828901560576⟩
theorem actual : trial.Checks (limits.errors 703 1647) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P074

end MigrationWitness
