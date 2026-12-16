import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P053
def rawL : Nat := angleNat% "packed/p053/l.bin"
def rawR : Nat := angleNat% "packed/p053/r.bin"
def rawQ : Nat := angleNat% "packed/p053/q.bin"
def rawB : Nat := angleNat% "packed/p053/b.bin"
def rawP : Nat := angleNat% "packed/p053/p.bin"
def rawMu : Nat := angleNat% "packed/p053/mu.bin"

def trial := piece 2135 38 2038 2025 7199186 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨149779872709899778256524935073573447044001143835300838332114312031195142161002485907027710014990976,2666151523411714766375947886179236459397132202362867452559106560873391942337507438557336082746331182247040,36862663696001879744034565095707821130300234422906469550180941388994029211623933076764033683276334429325854124240384⟩
theorem actual : trial.Checks (limits.errors 703 2135) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P053

end MigrationWitness
