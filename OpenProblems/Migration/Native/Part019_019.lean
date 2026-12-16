import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P019
def rawL : Nat := angleNat% "packed/p019/l.bin"
def rawR : Nat := angleNat% "packed/p019/r.bin"
def rawQ : Nat := angleNat% "packed/p019/q.bin"
def rawB : Nat := angleNat% "packed/p019/b.bin"
def rawP : Nat := angleNat% "packed/p019/p.bin"
def rawMu : Nat := angleNat% "packed/p019/mu.bin"

def trial := piece 2231 48 2124 2117 949390 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨341180029228406619905700155115723464036220664928796278675482618896023540201125113438550614622336,6620070429582915935090347337588499327131297139843812077461477078844199423911282904233552177564749656032,11809780680296830015778032897539509987615311929172115703962489044089444934480621734283589901157414128065993287168⟩
theorem actual : trial.Checks (limits.errors 703 2231) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P019

end MigrationWitness
