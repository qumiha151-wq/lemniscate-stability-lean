import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P396
def rawL : Nat := angleNat% "packed/p396/l.bin"
def rawR : Nat := angleNat% "packed/p396/r.bin"
def rawQ : Nat := angleNat% "packed/p396/q.bin"
def rawB : Nat := angleNat% "packed/p396/b.bin"
def rawP : Nat := angleNat% "packed/p396/p.bin"
def rawMu : Nat := angleNat% "packed/p396/mu.bin"

def trial := piece 231 20 219 219 6174310598 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨57368249804355606080372646911999989977232064661398221929802700400008972163603757706691072124924754005486270121242148186112,12260318773094754395815075135477272746734783217973506170971818658904212192408171476814587223592414718668679655899718504575275808,35471477805208118243455547164806675228028309330838206188354298701362016462627938512755232877133902231466134254055036855713058899727523503104⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P396

namespace P395
def rawL : Nat := angleNat% "packed/p395/l.bin"
def rawR : Nat := angleNat% "packed/p395/r.bin"
def rawQ : Nat := angleNat% "packed/p395/q.bin"
def rawB : Nat := angleNat% "packed/p395/b.bin"
def rawP : Nat := angleNat% "packed/p395/p.bin"
def rawMu : Nat := angleNat% "packed/p395/mu.bin"

def trial := piece 231 20 219 219 6061969159 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨62199207550473097499564720692556173846008542352156390000485717909401684091639456170664504350176654419197844045470676396032,13179985880449677227298654634388538210493655389569454963478622737349309651700266735538057563420935384085103356016003797071336320,36833758376765378931915870214735933374995476422572157803663283275923113066962904236844339151485227155325002463361422382186721693073678741504⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P395

namespace P394
def rawL : Nat := angleNat% "packed/p394/l.bin"
def rawR : Nat := angleNat% "packed/p394/r.bin"
def rawQ : Nat := angleNat% "packed/p394/q.bin"
def rawB : Nat := angleNat% "packed/p394/b.bin"
def rawP : Nat := angleNat% "packed/p394/p.bin"
def rawMu : Nat := angleNat% "packed/p394/mu.bin"

def trial := piece 231 20 221 219 5959161898 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨65675425318410578136590616957521814785163814198285117844324856023062337901209681995437789825151890149797065902106384976768,14251813341513944280266929329839372627438675389749532729465213125126889711094305236280041769425778427867407832885895432673099264,29484031801989360215158431083855600899229371858497446687662774453187898038923660733044413944080222937410191331019614126707765819102964649472⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P394

namespace P393
def rawL : Nat := angleNat% "packed/p393/l.bin"
def rawR : Nat := angleNat% "packed/p393/r.bin"
def rawQ : Nat := angleNat% "packed/p393/q.bin"
def rawB : Nat := angleNat% "packed/p393/b.bin"
def rawP : Nat := angleNat% "packed/p393/p.bin"
def rawMu : Nat := angleNat% "packed/p393/mu.bin"

def trial := piece 231 20 221 221 5866185713 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨72688315262243333015595338466770120151321278152705228822770642036304728791585642426964363672970640317477534451962995307520,15653528194608780989973935466590324491658710681630314423998431597336170843234528375062610400844815674250078489695734908500889248,19745842183842936704795955333817899624428622820704225257025639833225226377960540359748829439527877264070862694107484256173795680017571640832⟩
theorem actual : trial.Checks (limits.errors 703 231) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P393

end MigrationWitness
