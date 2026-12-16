import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P005
def rawL : Nat := angleNat% "packed/p005/l.bin"
def rawR : Nat := angleNat% "packed/p005/r.bin"
def rawQ : Nat := angleNat% "packed/p005/q.bin"
def rawB : Nat := angleNat% "packed/p005/b.bin"
def rawP : Nat := angleNat% "packed/p005/p.bin"
def rawMu : Nat := angleNat% "packed/p005/mu.bin"

def trial := piece 1983 50 1897 1950 101007 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨7068001736335517831317692057513306016143508958872154794597088688362796766699448883514451387511424,110335565258944497633138733516588094495870395864403808349689383493895199280483483663528453770328806150624,839759989306007859357452560534418436950747933010533227575213890911810401898931387385447908579360759193566000384⟩
theorem actual : trial.Checks (limits.errors 703 1983) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P005

end MigrationWitness
