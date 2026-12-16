import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P045
def rawL : Nat := angleNat% "packed/p045/l.bin"
def rawR : Nat := angleNat% "packed/p045/r.bin"
def rawQ : Nat := angleNat% "packed/p045/q.bin"
def rawB : Nat := angleNat% "packed/p045/b.bin"
def rawP : Nat := angleNat% "packed/p045/p.bin"
def rawMu : Nat := angleNat% "packed/p045/mu.bin"

def trial := piece 2175 38 2081 2085 5797437 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨81195140024037115482764320760469402321372724310020693122553182031798029985900108330461295371412480,1566566622132072572725052609701095708176441102043953383771893161678034905806064935765712659891502351391360,9000684079792337525001620924125863236446841323945298271281069019062807543281247293237158295400030837117069218302464⟩
theorem actual : trial.Checks (limits.errors 703 2175) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P045

end MigrationWitness
