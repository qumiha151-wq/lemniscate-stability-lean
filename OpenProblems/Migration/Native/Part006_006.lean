import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P006
def rawL : Nat := angleNat% "packed/p006/l.bin"
def rawR : Nat := angleNat% "packed/p006/r.bin"
def rawQ : Nat := angleNat% "packed/p006/q.bin"
def rawB : Nat := angleNat% "packed/p006/b.bin"
def rawP : Nat := angleNat% "packed/p006/p.bin"
def rawMu : Nat := angleNat% "packed/p006/mu.bin"

def trial := piece 2015 50 1950 1973 118697 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨13480646943953972264850382121013154859475680427215876229611404783600039687106446109889542515627776,238124791696623952832296475207862129880094368809698283794640318469681078055425160956516183584763195977472,1431573704781003562170192856404811165805070241681888802135634830057390375746956697218061537411981405902297651968⟩
theorem actual : trial.Checks (limits.errors 703 2015) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P006

end MigrationWitness
