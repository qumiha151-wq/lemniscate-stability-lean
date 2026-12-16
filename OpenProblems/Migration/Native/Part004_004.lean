import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P004
def rawL : Nat := angleNat% "packed/p004/l.bin"
def rawR : Nat := angleNat% "packed/p004/r.bin"
def rawQ : Nat := angleNat% "packed/p004/q.bin"
def rawB : Nat := angleNat% "packed/p004/b.bin"
def rawP : Nat := angleNat% "packed/p004/p.bin"
def rawMu : Nat := angleNat% "packed/p004/mu.bin"

def trial := piece 1919 52 1858 1897 86136 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨41380334360646777673299658119006209212564213986950892090032624900425264458837994456142951087475712,644020671709526339024034862653688582223371619715429817881664911398405341755720535666787576289176084293600,711391354150924837348660720483000738198272762394409745545102917837140801399856459182745178863751437458252838912⟩
theorem actual : trial.Checks (limits.errors 703 1919) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P004

end MigrationWitness
