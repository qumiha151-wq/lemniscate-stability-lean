import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P017
def rawL : Nat := angleNat% "packed/p017/l.bin"
def rawR : Nat := angleNat% "packed/p017/r.bin"
def rawQ : Nat := angleNat% "packed/p017/q.bin"
def rawB : Nat := angleNat% "packed/p017/b.bin"
def rawP : Nat := angleNat% "packed/p017/p.bin"
def rawMu : Nat := angleNat% "packed/p017/mu.bin"

def trial := piece 2231 48 2137 2123 689426 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨859949084503558991008826454815151179947857093524417018351824539552800914745842795272059655542016,17108092694574392096521416559103609407129562751145766469469475227001317407901066798080629354751072163072,21182864127407657460152153436651798509508957696398258791126227826559858597059091819737330339017546176980845751808⟩
theorem actual : trial.Checks (limits.errors 703 2231) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P017

end MigrationWitness
