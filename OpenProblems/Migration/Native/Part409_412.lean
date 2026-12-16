import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P412
def rawL : Nat := angleNat% "packed/p412/l.bin"
def rawR : Nat := angleNat% "packed/p412/r.bin"
def rawQ : Nat := angleNat% "packed/p412/q.bin"
def rawB : Nat := angleNat% "packed/p412/b.bin"
def rawP : Nat := angleNat% "packed/p412/p.bin"
def rawMu : Nat := angleNat% "packed/p412/mu.bin"

def trial := piece 207 22 202 203 7765548143 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10271262707995058919624759235566182092846501926796540026963855777834175497658507305047986900040680206944627469755038211459072,1794147029139342330286423923184060188220750125141860415101234990512558237739176020606145640264836902241403451486047302858860076256,272233027134343753054498053433920475382104409496713623331054465728505040985894500180444067909216824094553435046671696236675171978468850257920⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P412

namespace P411
def rawL : Nat := angleNat% "packed/p411/l.bin"
def rawR : Nat := angleNat% "packed/p411/r.bin"
def rawQ : Nat := angleNat% "packed/p411/q.bin"
def rawB : Nat := angleNat% "packed/p411/b.bin"
def rawP : Nat := angleNat% "packed/p411/p.bin"
def rawMu : Nat := angleNat% "packed/p411/mu.bin"

def trial := piece 215 22 202 202 7646050190 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨640258965861905686201207609520965635812074265251479664686227139665900624749432387860307655415731128650420858171746648556544,114701446866270433217046170303771762264405172584214027348367102919708914782422671007288425677343033716724260324494648975668597248,542772360157760681911050217371597806057764371625019184004427840960389040430878313851808859190877170842732801538806087223003712041610437203968⟩
theorem actual : trial.Checks (limits.errors 703 215) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P411

namespace P410
def rawL : Nat := angleNat% "packed/p410/l.bin"
def rawR : Nat := angleNat% "packed/p410/r.bin"
def rawQ : Nat := angleNat% "packed/p410/q.bin"
def rawB : Nat := angleNat% "packed/p410/b.bin"
def rawP : Nat := angleNat% "packed/p410/p.bin"
def rawMu : Nat := angleNat% "packed/p410/mu.bin"

def trial := piece 215 22 207 202 7531703363 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1098565160893918587327467988421545849799530956339320382442796132076515048395140196227993726324163298823290756215145314125312,203554725179789454641471092505684218625294515303638587209230710066030655166095539646425330489702946356169716939604037069895742464,442089724157580607144018351076203183643344267469794141891949415647744989454194806395685789699755496852857716808107678914014211798236694686976⟩
theorem actual : trial.Checks (limits.errors 703 215) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P410

namespace P409
def rawL : Nat := angleNat% "packed/p409/l.bin"
def rawR : Nat := angleNat% "packed/p409/r.bin"
def rawQ : Nat := angleNat% "packed/p409/q.bin"
def rawB : Nat := angleNat% "packed/p409/b.bin"
def rawP : Nat := angleNat% "packed/p409/p.bin"
def rawMu : Nat := angleNat% "packed/p409/mu.bin"

def trial := piece 215 22 207 207 7422358850 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1677245974571821991869738122192347922563629979780807676664825902612892805762751239906947014184033801323662339181687099117568,310160455084496898459200319980778128054797174531299393955999462515462493969905473358308904065608833405102264193190298218408890752,196351719978295924467780852974226081886115181404103822686929487581600566894925708132471432381370579638769277305509272626634262751599807972352⟩
theorem actual : trial.Checks (limits.errors 703 215) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P409

end MigrationWitness
