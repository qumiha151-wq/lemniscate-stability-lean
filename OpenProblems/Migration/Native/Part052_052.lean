import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P052
def rawL : Nat := angleNat% "packed/p052/l.bin"
def rawR : Nat := angleNat% "packed/p052/r.bin"
def rawQ : Nat := angleNat% "packed/p052/q.bin"
def rawB : Nat := angleNat% "packed/p052/b.bin"
def rawP : Nat := angleNat% "packed/p052/p.bin"
def rawMu : Nat := angleNat% "packed/p052/mu.bin"

def trial := piece 2143 38 2048 2038 7007856 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨193125155848204910972361453794308861139974804030889972987092600997668047819865856502083452643281664,3483375285398237872111409242999512269775471058743380095694125501472972539443850679557962955380647005106560,37496063856294567969562145883434087969110881369931998591002067507227326167317507250497920152194230333571848696688640⟩
theorem actual : trial.Checks (limits.errors 703 2143) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P052

end MigrationWitness
