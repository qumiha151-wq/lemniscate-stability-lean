import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P099
def rawL : Nat := angleNat% "packed/p099/l.bin"
def rawR : Nat := angleNat% "packed/p099/r.bin"
def rawQ : Nat := angleNat% "packed/p099/q.bin"
def rawB : Nat := angleNat% "packed/p099/b.bin"
def rawP : Nat := angleNat% "packed/p099/p.bin"
def rawMu : Nat := angleNat% "packed/p099/mu.bin"

def trial := piece 1535 38 1492 1456 20635227 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2462883226352602578448222393175528979100493173224883914758243057357007394598562549729985292269137147648,22556094491167023711571205451433100016616052796972501207584134244900309028386436128332296774047379987678634624,119147630685943488126825646556993459115036092047789297646773275526347324668250778463346144994732832566473300318268298240⟩
theorem actual : trial.Checks (limits.errors 703 1535) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P099

namespace P098
def rawL : Nat := angleNat% "packed/p098/l.bin"
def rawR : Nat := angleNat% "packed/p098/r.bin"
def rawQ : Nat := angleNat% "packed/p098/q.bin"
def rawB : Nat := angleNat% "packed/p098/b.bin"
def rawP : Nat := angleNat% "packed/p098/p.bin"
def rawMu : Nat := angleNat% "packed/p098/mu.bin"

def trial := piece 1559 38 1519 1492 19309326 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3512731298219611864451029876780947502645849984108598104983202561570201515532240665376418149953802466944,33275921101184064721313574893106392742558988625284901000267630407112519631964513105483090075384503284350287808,84605061150544042145810114009694482517651985765536876493617032909036754950318289704202369147510456121098853242161661440⟩
theorem actual : trial.Checks (limits.errors 703 1559) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P098

end MigrationWitness
