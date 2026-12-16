import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P105
def rawL : Nat := angleNat% "packed/p105/l.bin"
def rawR : Nat := angleNat% "packed/p105/r.bin"
def rawQ : Nat := angleNat% "packed/p105/q.bin"
def rawB : Nat := angleNat% "packed/p105/b.bin"
def rawP : Nat := angleNat% "packed/p105/p.bin"
def rawMu : Nat := angleNat% "packed/p105/mu.bin"

def trial := piece 1399 38 1366 1351 22016671 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨11868241702102950864328093528629326017231844256479264779990477597719286735646401794328694468662854063744,90720668504235334094348776928810474240244607596181996618972608382550239492717338138294882465413201016207118624,182262504617413784764346961364648672797034332856207106631167871019798783311146086028237100015693820959668798494696933632⟩
theorem actual : trial.Checks (limits.errors 703 1399) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P105

namespace P104
def rawL : Nat := angleNat% "packed/p104/l.bin"
def rawR : Nat := angleNat% "packed/p104/r.bin"
def rawQ : Nat := angleNat% "packed/p104/q.bin"
def rawB : Nat := angleNat% "packed/p104/b.bin"
def rawP : Nat := angleNat% "packed/p104/p.bin"
def rawMu : Nat := angleNat% "packed/p104/mu.bin"

def trial := piece 1431 38 1396 1366 22240560 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6041530827212576439859654572948578622024806550829647520805728381128530179614240720708880948489595786368,48137277872080823979453182903168987577857328830962418402806708307128010485098558312428493614319527393541804256,156992799377230641311904579176430238556065276112367813667430409880803983160033106854672902620794009414277742293550170112⟩
theorem actual : trial.Checks (limits.errors 703 1431) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P104

end MigrationWitness
