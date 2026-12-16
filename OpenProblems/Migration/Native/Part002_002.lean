import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P002
def rawL : Nat := angleNat% "packed/p002/l.bin"
def rawR : Nat := angleNat% "packed/p002/r.bin"
def rawQ : Nat := angleNat% "packed/p002/q.bin"
def rawB : Nat := angleNat% "packed/p002/b.bin"
def rawP : Nat := angleNat% "packed/p002/p.bin"
def rawMu : Nat := angleNat% "packed/p002/mu.bin"

def trial := piece 1783 60 1716 1784 62602 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨130057259319315822221821223779505770549953682065422130659174735882287358395357775546827408215824768,1620168599945733782005185466953355152778360717415646104932942815742191071608988617988268808406976663703104,312156266365740780837532990755063660462953654350920605391315700521331747393591608094345029445918237575411814400⟩
theorem actual : trial.Checks (limits.errors 703 1783) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P002

end MigrationWitness
