import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P035
def rawL : Nat := angleNat% "packed/p035/l.bin"
def rawR : Nat := angleNat% "packed/p035/r.bin"
def rawQ : Nat := angleNat% "packed/p035/q.bin"
def rawB : Nat := angleNat% "packed/p035/b.bin"
def rawP : Nat := angleNat% "packed/p035/p.bin"
def rawMu : Nat := angleNat% "packed/p035/mu.bin"

def trial := piece 2239 44 2141 2127 4545244 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨9306784790958322024088813705123360469018222414690748409887647159978452990506175601577712517629056,186102694644713653610397107966444691945637309890314521965917332694018299306221744354492684859330286984096,1409946938138254818353061864291692718751696985259682406213588298619139697002979351409609604345509210974007531754496⟩
theorem actual : trial.Checks (limits.errors 703 2239) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P035

end MigrationWitness
