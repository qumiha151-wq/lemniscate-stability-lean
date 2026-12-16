import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P015
def rawL : Nat := angleNat% "packed/p015/l.bin"
def rawR : Nat := angleNat% "packed/p015/r.bin"
def rawQ : Nat := angleNat% "packed/p015/q.bin"
def rawB : Nat := angleNat% "packed/p015/b.bin"
def rawP : Nat := angleNat% "packed/p015/p.bin"
def rawMu : Nat := angleNat% "packed/p015/mu.bin"

def trial := piece 2239 48 2137 2150 500779 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨506234896362556033086417788523421422904628208461439445783038904766275414557949771127608507191040,10057726439438716370214807868080118956268449471322620941671848791613549884477026814818104219670245865184,4155162178104379240349441044726185952349444745165274199888143267372977606599509650648122790137963001244635712256⟩
theorem actual : trial.Checks (limits.errors 703 2239) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P015

end MigrationWitness
