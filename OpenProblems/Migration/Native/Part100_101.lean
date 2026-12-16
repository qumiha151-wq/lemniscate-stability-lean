import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P101
def rawL : Nat := angleNat% "packed/p101/l.bin"
def rawR : Nat := angleNat% "packed/p101/r.bin"
def rawQ : Nat := angleNat% "packed/p101/q.bin"
def rawB : Nat := angleNat% "packed/p101/b.bin"
def rawP : Nat := angleNat% "packed/p101/p.bin"
def rawMu : Nat := angleNat% "packed/p101/mu.bin"

def trial := piece 1471 40 1447 1434 22768107 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨19353033635961242978308723195517486799829007100878761812534457305127969805500077882777664375240040831744,164546176808314480344912726813735135707788188022206375693733304040005458942483712896614385123712960903964585344,136725244492549064044674061452766231269122354515647185823252219922683566240792923409642879659705645546613361264008161536⟩
theorem actual : trial.Checks (limits.errors 703 1471) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P101

namespace P100
def rawL : Nat := angleNat% "packed/p100/l.bin"
def rawR : Nat := angleNat% "packed/p100/r.bin"
def rawQ : Nat := angleNat% "packed/p100/q.bin"
def rawB : Nat := angleNat% "packed/p100/b.bin"
def rawP : Nat := angleNat% "packed/p100/p.bin"
def rawMu : Nat := angleNat% "packed/p100/mu.bin"

def trial := piece 1503 38 1456 1447 22112907 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3095861044112996189867976470819048390761836483184748159764709216113463073660418326431587819759016872192,27328713216447092296294698303500899284316457293862962526854405449427423916243921787669132257170741343595191776,143904720836970969796274476605684097183487632688297097540676857623234200282122527234558518580398901355466716119689428736⟩
theorem actual : trial.Checks (limits.errors 703 1503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P100

end MigrationWitness
