import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P057
def rawL : Nat := angleNat% "packed/p057/l.bin"
def rawR : Nat := angleNat% "packed/p057/r.bin"
def rawQ : Nat := angleNat% "packed/p057/q.bin"
def rawB : Nat := angleNat% "packed/p057/b.bin"
def rawP : Nat := angleNat% "packed/p057/p.bin"
def rawMu : Nat := angleNat% "packed/p057/mu.bin"

def trial := piece 2039 38 1960 1936 8045315 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨655753949736647877358161595974909821151072346570281890898174742283388610820186633719801439442750080,10579653399125061642660430559420876390986803047499710268376305910402330164408859356134397365160260864915200,66647383306477854000792316818560206758334510511202827344221671286175896111976777188797576567283788941316265202481152⟩
theorem actual : trial.Checks (limits.errors 703 2039) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P057

end MigrationWitness
