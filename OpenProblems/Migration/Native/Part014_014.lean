import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P014
def rawL : Nat := angleNat% "packed/p014/l.bin"
def rawR : Nat := angleNat% "packed/p014/r.bin"
def rawQ : Nat := angleNat% "packed/p014/q.bin"
def rawB : Nat := angleNat% "packed/p014/b.bin"
def rawP : Nat := angleNat% "packed/p014/p.bin"
def rawMu : Nat := angleNat% "packed/p014/mu.bin"

def trial := piece 2231 48 2137 2137 426437 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨602241819950794396542399599870587643268027583218865277160655785906516091494059962302653424324352,11947742049970670534796227557273849548066376677984396109474330745422387337562835108473512049443232074848,5824207813605123122181456307435094279893121101292697232191163985643292943957271627489866690981501459993749971968⟩
theorem actual : trial.Checks (limits.errors 703 2231) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P014

end MigrationWitness
