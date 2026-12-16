import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P044
def rawL : Nat := angleNat% "packed/p044/l.bin"
def rawR : Nat := angleNat% "packed/p044/r.bin"
def rawQ : Nat := angleNat% "packed/p044/q.bin"
def rawB : Nat := angleNat% "packed/p044/b.bin"
def rawP : Nat := angleNat% "packed/p044/p.bin"
def rawMu : Nat := angleNat% "packed/p044/mu.bin"

def trial := piece 2167 40 2078 2081 5648222 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨107009894999103471552829978054400234565470985918971938792183520031855224975072637654464671981090816,2059819758669843505152007803951526629885843938628922398749814764466529904565106995446095500750723670738176,8504352458476515797820895554685174810557841672485304948380242957650086306058301511798165370800108656905591551366656⟩
theorem actual : trial.Checks (limits.errors 703 2167) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P044

end MigrationWitness
