import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P046
def rawL : Nat := angleNat% "packed/p046/l.bin"
def rawR : Nat := angleNat% "packed/p046/r.bin"
def rawQ : Nat := angleNat% "packed/p046/q.bin"
def rawB : Nat := angleNat% "packed/p046/b.bin"
def rawP : Nat := angleNat% "packed/p046/p.bin"
def rawMu : Nat := angleNat% "packed/p046/mu.bin"

def trial := piece 2175 38 2085 2077 5951596 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨97981944184291567175988436608193650256769248084709419745105184412777329941702385226223976903869568,1889168413887905896199460977003043389240914872749302042099348760563443922983626361892555809965823136598848,12965975893065977913991714408532947817929104114746505511012646336198425141105248256086611544686633721474556780853248⟩
theorem actual : trial.Checks (limits.errors 703 2175) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P046

end MigrationWitness
