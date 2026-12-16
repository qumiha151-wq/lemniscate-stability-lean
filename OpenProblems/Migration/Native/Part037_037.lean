import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P037
def rawL : Nat := angleNat% "packed/p037/l.bin"
def rawR : Nat := angleNat% "packed/p037/r.bin"
def rawQ : Nat := angleNat% "packed/p037/q.bin"
def rawB : Nat := angleNat% "packed/p037/b.bin"
def rawP : Nat := angleNat% "packed/p037/p.bin"
def rawMu : Nat := angleNat% "packed/p037/mu.bin"

def trial := piece 2223 42 2122 2117 4759540 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨13684168767993993027040590027272745732190558828334687587988991169481251841627150022631048100336000,265625736392829843138722602283484056101135285569149771238594295104256248606895769435251950377235549630752,1994325028665518989521634699197095890138971069137434240914505981690977853712683716353902249274322194712664430089216⟩
theorem actual : trial.Checks (limits.errors 703 2223) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P037

end MigrationWitness
