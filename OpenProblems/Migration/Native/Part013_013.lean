import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P013
def rawL : Nat := angleNat% "packed/p013/l.bin"
def rawR : Nat := angleNat% "packed/p013/r.bin"
def rawQ : Nat := angleNat% "packed/p013/q.bin"
def rawB : Nat := angleNat% "packed/p013/b.bin"
def rawP : Nat := angleNat% "packed/p013/p.bin"
def rawMu : Nat := angleNat% "packed/p013/mu.bin"

def trial := piece 2215 48 2131 2137 363738 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨966462651229344756644761134698692858949850122974917549960183785155538106451264660209587487992832,19922311311645554107678453987675152850364790086431378974538453517644739195979013240803556743751150089856,4248397479134272782514557562026854380792542004500908721993796818036656801562685001111679199026440117841761943552⟩
theorem actual : trial.Checks (limits.errors 703 2215) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P013

end MigrationWitness
