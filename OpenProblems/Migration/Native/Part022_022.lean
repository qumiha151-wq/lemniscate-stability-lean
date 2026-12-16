import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P022
def rawL : Nat := angleNat% "packed/p022/l.bin"
def rawR : Nat := angleNat% "packed/p022/r.bin"
def rawQ : Nat := angleNat% "packed/p022/q.bin"
def rawB : Nat := angleNat% "packed/p022/b.bin"
def rawP : Nat := angleNat% "packed/p022/p.bin"
def rawMu : Nat := angleNat% "packed/p022/mu.bin"

def trial := piece 2191 48 2103 2123 1534322 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5084409364232162123647480618877834854519726930537556199181945945380472903085902002909349095469568,100335108137249929404859465340131003061594124166304893879226954746458079783272836842125425392805061816288,38896572714854769527214142701751303193850671734564422314730142789197631955340735810500989064743422534697247995904⟩
theorem actual : trial.Checks (limits.errors 703 2191) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P022

end MigrationWitness
