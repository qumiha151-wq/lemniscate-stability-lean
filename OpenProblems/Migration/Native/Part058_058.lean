import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P058
def rawL : Nat := angleNat% "packed/p058/l.bin"
def rawR : Nat := angleNat% "packed/p058/r.bin"
def rawQ : Nat := angleNat% "packed/p058/q.bin"
def rawB : Nat := angleNat% "packed/p058/b.bin"
def rawP : Nat := angleNat% "packed/p058/p.bin"
def rawMu : Nat := angleNat% "packed/p058/mu.bin"

def trial := piece 2039 38 1936 1900 8275561 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨105376659116423215414162232260883741363860808708003289411127100128469305892410954417940131984721152,1667506020785542731778493651702597310448079912156299992121390553743639961190019815701130927258145102174208,96832618555022172468732619521201517144209061738887782850506355002422153247751894866960635073277628510767317819080448⟩
theorem actual : trial.Checks (limits.errors 703 2039) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P058

end MigrationWitness
