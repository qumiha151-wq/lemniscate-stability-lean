import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P043
def rawL : Nat := angleNat% "packed/p043/l.bin"
def rawR : Nat := angleNat% "packed/p043/r.bin"
def rawQ : Nat := angleNat% "packed/p043/q.bin"
def rawB : Nat := angleNat% "packed/p043/b.bin"
def rawP : Nat := angleNat% "packed/p043/p.bin"
def rawMu : Nat := angleNat% "packed/p043/mu.bin"

def trial := piece 2167 40 2083 2078 5503743 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨68095757679631709608915673037430285089822944823465226824028623428462405376189291175029362396370816,1329758317668049795386186242026007290418144179220386132324489095798690385512922901464134232398165814869280,5460913270129039252033489615123796816418586937220730128436585122663684199056328282945601093253043053444251300431616⟩
theorem actual : trial.Checks (limits.errors 703 2167) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P043

end MigrationWitness
