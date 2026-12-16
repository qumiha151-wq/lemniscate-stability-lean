import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P012
def rawL : Nat := angleNat% "packed/p012/l.bin"
def rawR : Nat := angleNat% "packed/p012/r.bin"
def rawQ : Nat := angleNat% "packed/p012/q.bin"
def rawB : Nat := angleNat% "packed/p012/b.bin"
def rawP : Nat := angleNat% "packed/p012/p.bin"
def rawMu : Nat := angleNat% "packed/p012/mu.bin"

def trial := piece 2199 48 2105 2131 309584 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1447941455193539720409516253425227819720177349050101853422277965206892722119627481269879337109504,29378514212001867740565897895301942931857547809983981180327041711010147081808532374030578860357538995040,2556156542650388779100418625292693552065782536075957652652057668957737387168641425367473124311882594026788536320⟩
theorem actual : trial.Checks (limits.errors 703 2199) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P012

end MigrationWitness
