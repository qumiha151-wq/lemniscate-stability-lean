import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P048
def rawL : Nat := angleNat% "packed/p048/l.bin"
def rawR : Nat := angleNat% "packed/p048/r.bin"
def rawQ : Nat := angleNat% "packed/p048/q.bin"
def rawB : Nat := angleNat% "packed/p048/b.bin"
def rawP : Nat := angleNat% "packed/p048/p.bin"
def rawMu : Nat := angleNat% "packed/p048/mu.bin"

def trial := piece 2167 38 2077 2075 6277752 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨177370057946887322626892219767670482903172440598512907387973437908184277534780833001520817772352384,3352949503920374748077687945683818311977633312298956428106082287210818843909678775588970694314424055606272,18476706601911233455372364765854369191057619666671409870110513487569432196668422590821524714923779900525197142202368⟩
theorem actual : trial.Checks (limits.errors 703 2167) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P048

end MigrationWitness
