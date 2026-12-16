import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P047
def rawL : Nat := angleNat% "packed/p047/l.bin"
def rawR : Nat := angleNat% "packed/p047/r.bin"
def rawQ : Nat := angleNat% "packed/p047/q.bin"
def rawB : Nat := angleNat% "packed/p047/b.bin"
def rawP : Nat := angleNat% "packed/p047/p.bin"
def rawMu : Nat := angleNat% "packed/p047/mu.bin"

def trial := piece 2167 38 2077 2077 6111436 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨179787272849300242583346239746179023801792895111715766341720591947411738804305622528541596939606912,3413505928248824361596438178121172628489018430304236430139254329179108257165562709474014234101433778058368,17623113907823768649675904669983974293452181767178391377519947842266438086377917023826158542610455167413567725996032⟩
theorem actual : trial.Checks (limits.errors 703 2167) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P047

end MigrationWitness
