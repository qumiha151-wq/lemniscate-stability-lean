import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P054
def rawL : Nat := angleNat% "packed/p054/l.bin"
def rawR : Nat := angleNat% "packed/p054/r.bin"
def rawQ : Nat := angleNat% "packed/p054/q.bin"
def rawB : Nat := angleNat% "packed/p054/b.bin"
def rawP : Nat := angleNat% "packed/p054/p.bin"
def rawMu : Nat := angleNat% "packed/p054/mu.bin"

def trial := piece 2127 38 2025 1999 7403619 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨96166639177184732067634901736715806720634920429959911131608000762737385113701327320034044632456064,1684696729427610517287322787785644232614065133575975931051798984567919443523486201458681321693906411120992,54951898841047780811638046850347389067595298298354318547562765649737428059301941998001781209030857520773887842174976⟩
theorem actual : trial.Checks (limits.errors 703 2127) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P054

end MigrationWitness
