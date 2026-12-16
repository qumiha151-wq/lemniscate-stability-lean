import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P103
def rawL : Nat := angleNat% "packed/p103/l.bin"
def rawR : Nat := angleNat% "packed/p103/r.bin"
def rawQ : Nat := angleNat% "packed/p103/q.bin"
def rawB : Nat := angleNat% "packed/p103/b.bin"
def rawP : Nat := angleNat% "packed/p103/p.bin"
def rawMu : Nat := angleNat% "packed/p103/mu.bin"

def trial := piece 1447 40 1417 1396 22560032 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10556623327615005865355972309818264216992007715233693048970535733662026720929214885569235865014234486784,86060421978155222080083457751390865931907537063623654945272260670718609734633829969333994780502304646731982016,128300940912017530187209208662211695328660349507321210086033374588925412105385084995651654308913082090048605578117906432⟩
theorem actual : trial.Checks (limits.errors 703 1447) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P103

namespace P102
def rawL : Nat := angleNat% "packed/p102/l.bin"
def rawR : Nat := angleNat% "packed/p102/r.bin"
def rawQ : Nat := angleNat% "packed/p102/q.bin"
def rawB : Nat := angleNat% "packed/p102/b.bin"
def rawP : Nat := angleNat% "packed/p102/p.bin"
def rawMu : Nat := angleNat% "packed/p102/mu.bin"

def trial := piece 1463 40 1434 1417 22952786 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨12556108802084114685823870188402212876957897301325511765538929539854202530966184603998317204912507026688,104814158723012574118243237934117656748255960711228859168579922874724672613999496457593216638409595750064508128,138907190774835388888402248592454874462698995057821634417076491069595407211346763415360588622935175593662449688775224320⟩
theorem actual : trial.Checks (limits.errors 703 1463) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P102

end MigrationWitness
