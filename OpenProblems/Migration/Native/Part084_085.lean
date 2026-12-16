import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P085
def rawL : Nat := angleNat% "packed/p085/l.bin"
def rawR : Nat := angleNat% "packed/p085/r.bin"
def rawQ : Nat := angleNat% "packed/p085/q.bin"
def rawB : Nat := angleNat% "packed/p085/b.bin"
def rawP : Nat := angleNat% "packed/p085/p.bin"
def rawMu : Nat := angleNat% "packed/p085/mu.bin"

def trial := piece 1663 36 1645 1641 15571121 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3109873626386161433669948704950774666269717711632882467293361733347858499945429271645292356882857439744,35464870558808350074876813721372625538282190312101975993385079893819653659860306334717045923791395875941206848,8933613042668672504985211868848751926543523702831163184122602566336724897974098237198480746295669701189318910003680000⟩
theorem actual : trial.Checks (limits.errors 703 1663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P085

namespace P084
def rawL : Nat := angleNat% "packed/p084/l.bin"
def rawR : Nat := angleNat% "packed/p084/r.bin"
def rawQ : Nat := angleNat% "packed/p084/q.bin"
def rawB : Nat := angleNat% "packed/p084/b.bin"
def rawP : Nat := angleNat% "packed/p084/p.bin"
def rawMu : Nat := angleNat% "packed/p084/mu.bin"

def trial := piece 1663 36 1639 1645 15792794 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2216778544825499285318340335999290129882391841490596322801721953066156167930653578225556469717675646208,25169291684335982264838270500537016433051859870435805183345893801153357214792828104188722575409903390106251040,6195064686740098871675870602060169384390065369829233702500150663631214707806169586261509280008117467192132845752344064⟩
theorem actual : trial.Checks (limits.errors 703 1663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P084

end MigrationWitness
