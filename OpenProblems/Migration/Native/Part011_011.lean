import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P011
def rawL : Nat := angleNat% "packed/p011/l.bin"
def rawR : Nat := angleNat% "packed/p011/r.bin"
def rawQ : Nat := angleNat% "packed/p011/q.bin"
def rawB : Nat := angleNat% "packed/p011/b.bin"
def rawP : Nat := angleNat% "packed/p011/p.bin"
def rawMu : Nat := angleNat% "packed/p011/mu.bin"

def trial := piece 2183 48 2098 2105 264119 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨917503490738163642059840424560378608759459062495169049851529233725185249070858663216890134429056,18139553228478077936865018782932738730645044140563507526909336496571536294001485349750579006527144351872,2749084407102957204081492129672597179677921662493582640447967107878661382641437619674056979740099912425898440704⟩
theorem actual : trial.Checks (limits.errors 703 2183) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P011

end MigrationWitness
