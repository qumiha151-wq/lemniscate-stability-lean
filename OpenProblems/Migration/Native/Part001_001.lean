import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P001
def rawL : Nat := angleNat% "packed/p001/l.bin"
def rawR : Nat := angleNat% "packed/p001/r.bin"
def rawQ : Nat := angleNat% "packed/p001/q.bin"
def rawB : Nat := angleNat% "packed/p001/b.bin"
def rawP : Nat := angleNat% "packed/p001/p.bin"
def rawMu : Nat := angleNat% "packed/p001/mu.bin"

def trial := piece 1783 78 1595 1716 52866 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨145089793609461036926976464590636301905668593548705018711225894264968342419589039027641557743872,1742849537052487782445152758606239533698289177076204184284440247749244033751900045360167739265666116288,131649857340814739007647805171785859431597339370872614446523965462722680924697041024458990044550169042480865792⟩
theorem actual : trial.Checks (limits.errors 703 1783) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P001

end MigrationWitness
