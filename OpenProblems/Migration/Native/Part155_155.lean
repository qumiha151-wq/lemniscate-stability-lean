import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P155
def rawL : Nat := angleNat% "packed/p155/l.bin"
def rawR : Nat := angleNat% "packed/p155/r.bin"
def rawQ : Nat := angleNat% "packed/p155/q.bin"
def rawB : Nat := angleNat% "packed/p155/b.bin"
def rawP : Nat := angleNat% "packed/p155/p.bin"
def rawMu : Nat := angleNat% "packed/p155/mu.bin"

def trial := piece 879 32 861 855 92287162 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨21890672198316955526270925923112941876957777966944344524369601756482698670507178126881301315662379403741824,68467757565800687755582456587731887698016148086332498153364696431237001619216324819295551237374003202208617055584,333274685678295838044412240767268504585111005573376082028779781081745114698855274412231686708479874359829706182650434944512⟩
theorem actual : trial.Checks (limits.errors 703 879) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P155

end MigrationWitness
