import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P083
def rawL : Nat := angleNat% "packed/p083/l.bin"
def rawR : Nat := angleNat% "packed/p083/r.bin"
def rawQ : Nat := angleNat% "packed/p083/q.bin"
def rawB : Nat := angleNat% "packed/p083/b.bin"
def rawP : Nat := angleNat% "packed/p083/p.bin"
def rawMu : Nat := angleNat% "packed/p083/mu.bin"

def trial := piece 1655 36 1632 1639 15880352 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2779369092998741652368251191455867131038551331132116202269767049449521424208296545540524407223265739776,31227970663731458039590672495599494962201317037411434543059026185962367299117330280836960345457735742420774496,6369752249210401236063942737539742191848068101868055548850818413004288617236556779835493118016028754892680221271826432⟩
theorem actual : trial.Checks (limits.errors 703 1655) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P083

namespace P082
def rawL : Nat := angleNat% "packed/p082/l.bin"
def rawR : Nat := angleNat% "packed/p082/r.bin"
def rawQ : Nat := angleNat% "packed/p082/q.bin"
def rawB : Nat := angleNat% "packed/p082/b.bin"
def rawP : Nat := angleNat% "packed/p082/p.bin"
def rawMu : Nat := angleNat% "packed/p082/mu.bin"

def trial := piece 1647 36 1625 1632 15662574 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3206379506915055015970556914562628659950187982170488359540895664678278178001859475193745726477284829952,35701628284200948850972845830772724150617770863136481626912140569127595492171611843515635310866274263689831744,6276042196354026360222798567722810140452738233364376395485237916367898177833395813321373039080282842375557421712492544⟩
theorem actual : trial.Checks (limits.errors 703 1647) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P082

end MigrationWitness
