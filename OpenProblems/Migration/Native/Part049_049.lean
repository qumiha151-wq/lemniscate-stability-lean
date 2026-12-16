import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P049
def rawL : Nat := angleNat% "packed/p049/l.bin"
def rawR : Nat := angleNat% "packed/p049/r.bin"
def rawQ : Nat := angleNat% "packed/p049/q.bin"
def rawB : Nat := angleNat% "packed/p049/b.bin"
def rawP : Nat := angleNat% "packed/p049/p.bin"
def rawMu : Nat := angleNat% "packed/p049/mu.bin"

def trial := piece 2167 38 2075 2072 6451897 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨150047312807325680430729465290634881665404183716530441442808693214474800255196694123209256246429312,2819193253326355717513204540760134848323632874957343694784675303571933720752173629637664644280451230412192,18606051239534209591863801918510085546306183468914085465881081173168912185698731640277110430484157279241735354880256⟩
theorem actual : trial.Checks (limits.errors 703 2167) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P049

end MigrationWitness
