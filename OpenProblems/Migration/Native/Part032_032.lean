import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P032
def rawL : Nat := angleNat% "packed/p032/l.bin"
def rawR : Nat := angleNat% "packed/p032/r.bin"
def rawQ : Nat := angleNat% "packed/p032/q.bin"
def rawB : Nat := angleNat% "packed/p032/b.bin"
def rawP : Nat := angleNat% "packed/p032/p.bin"
def rawMu : Nat := angleNat% "packed/p032/mu.bin"

def trial := piece 2247 46 2149 2147 4104654 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10372011033168296746155712930714663896610587728099196359999135066877712700619742258802382982645504,210934770386542292202543160982509504909464291486108443715694576611687804299389255634238318476573982413856,870246854858193498686138207056351743355246866944555442746344281250144433269714805036590982020615352894338780500992⟩
theorem actual : trial.Checks (limits.errors 703 2247) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P032

end MigrationWitness
