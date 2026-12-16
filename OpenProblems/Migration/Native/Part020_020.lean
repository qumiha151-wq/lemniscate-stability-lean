import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P020
def rawL : Nat := angleNat% "packed/p020/l.bin"
def rawR : Nat := angleNat% "packed/p020/r.bin"
def rawQ : Nat := angleNat% "packed/p020/q.bin"
def rawB : Nat := angleNat% "packed/p020/b.bin"
def rawP : Nat := angleNat% "packed/p020/p.bin"
def rawMu : Nat := angleNat% "packed/p020/mu.bin"

def trial := piece 2207 48 2117 2102 1114499 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨604224407111966169352808483588050851119724556116632669396836866790232830681798763390579254463360,11692800860847167066981291196878401947611715669355770960144425651535020399566572050492085146076306555488,18798163944604128819788844467474497618706651108753104178205613116969945741784304067306740887355769456363269559808⟩
theorem actual : trial.Checks (limits.errors 703 2207) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P020

end MigrationWitness
