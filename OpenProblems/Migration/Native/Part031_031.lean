import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P031
def rawL : Nat := angleNat% "packed/p031/l.bin"
def rawR : Nat := angleNat% "packed/p031/r.bin"
def rawQ : Nat := angleNat% "packed/p031/q.bin"
def rawB : Nat := angleNat% "packed/p031/b.bin"
def rawP : Nat := angleNat% "packed/p031/p.bin"
def rawMu : Nat := angleNat% "packed/p031/mu.bin"

def trial := piece 2255 46 2160 2149 3874111 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6578385249798186753331262102940899565198502750232148518560377776373069897404881086641710132112896,134794384689631706034061799789316573256020028031966999283655563581814189832105228784249709669516174015488,599206243586105996705527982720609144802100502943175744079507447072307010693800271176052183320216875578006847866112⟩
theorem actual : trial.Checks (limits.errors 703 2255) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P031

end MigrationWitness
