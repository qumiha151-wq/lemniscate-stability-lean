import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P003
def rawL : Nat := angleNat% "packed/p003/l.bin"
def rawR : Nat := angleNat% "packed/p003/r.bin"
def rawQ : Nat := angleNat% "packed/p003/q.bin"
def rawB : Nat := angleNat% "packed/p003/b.bin"
def rawP : Nat := angleNat% "packed/p003/p.bin"
def rawMu : Nat := angleNat% "packed/p003/mu.bin"

def trial := piece 1871 56 1784 1858 73427 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨15655448130646716034215528206525792762998298206641157450467798306427950741471716547326498885314944,225024593335232096777418819180774381150630492800371278317772553155498899575999026901254082063163785839232,355122895049702750388699360355344265429704718012517323960957458386857225825224350237860266602367928896731489536⟩
theorem actual : trial.Checks (limits.errors 703 1871) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P003

end MigrationWitness
