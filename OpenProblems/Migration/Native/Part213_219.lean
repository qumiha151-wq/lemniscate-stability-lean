import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P219
def rawL : Nat := angleNat% "packed/p219/l.bin"
def rawR : Nat := angleNat% "packed/p219/r.bin"
def rawQ : Nat := angleNat% "packed/p219/q.bin"
def rawB : Nat := angleNat% "packed/p219/b.bin"
def rawP : Nat := angleNat% "packed/p219/p.bin"
def rawMu : Nat := angleNat% "packed/p219/mu.bin"

def trial := piece 575 26 562 560 278822114 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨971517436630877020927789831066006649368553772479064614370992365417751285558807319396363139620539324297269015296,1309443146502177770588387719217959544486090964235107569161805844833169425680248815835424065532275706677186379109273984,15253223883349515213468108299510726503584884405901329280368249602417042553828387364167361211269473164105235975039736539915314688⟩
theorem actual : trial.Checks (limits.errors 703 575) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P219

namespace P218
def rawL : Nat := angleNat% "packed/p218/l.bin"
def rawR : Nat := angleNat% "packed/p218/r.bin"
def rawQ : Nat := angleNat% "packed/p218/q.bin"
def rawB : Nat := angleNat% "packed/p218/b.bin"
def rawP : Nat := angleNat% "packed/p218/p.bin"
def rawMu : Nat := angleNat% "packed/p218/mu.bin"

def trial := piece 583 26 569 562 273724946 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨343043036078009082402641989884644274722397468018117689252837465290527897705153307375920527778553510434523169920,475377221693439054110343794464124496069538922008952986119330910978431088020968300635913474715013776578755498242507904,11163111429551607487414234133740281110174793606794305191627888294446013600026312399516317449114843341348437840283463666951735296⟩
theorem actual : trial.Checks (limits.errors 703 583) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P218

namespace P217
def rawL : Nat := angleNat% "packed/p217/l.bin"
def rawR : Nat := angleNat% "packed/p217/r.bin"
def rawQ : Nat := angleNat% "packed/p217/q.bin"
def rawB : Nat := angleNat% "packed/p217/b.bin"
def rawP : Nat := angleNat% "packed/p217/p.bin"
def rawMu : Nat := angleNat% "packed/p217/mu.bin"

def trial := piece 583 26 571 569 268674369 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨572370524163240351769885946670928714326822617257077752860032640145991866599392964143162893624707962517932725120,794389765137917289275894448009170415085794981005637254994403806592360595515977610731065714430082502198163360373241824,7183122700822647558166180442991963017488313851346246558600169618488841887315232524030419621369838343693999390765992571344501504⟩
theorem actual : trial.Checks (limits.errors 703 583) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P217

namespace P216
def rawL : Nat := angleNat% "packed/p216/l.bin"
def rawR : Nat := angleNat% "packed/p216/r.bin"
def rawQ : Nat := angleNat% "packed/p216/q.bin"
def rawB : Nat := angleNat% "packed/p216/b.bin"
def rawP : Nat := angleNat% "packed/p216/p.bin"
def rawMu : Nat := angleNat% "packed/p216/mu.bin"

def trial := piece 591 26 573 571 263839302 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨207637714772296946688541689610553376188948204633944281530871562247372807320962445274755255926974888078236356608,294793071498607583248931189128195815412867894605668922037975461563098164577978759218867091817140796381662789646721344,8272823321472727968475099586478296880724650858530928497095576314680720583903002334949763513501847260125738336542585861377535488⟩
theorem actual : trial.Checks (limits.errors 703 591) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P216

namespace P215
def rawL : Nat := angleNat% "packed/p215/l.bin"
def rawR : Nat := angleNat% "packed/p215/r.bin"
def rawQ : Nat := angleNat% "packed/p215/q.bin"
def rawB : Nat := angleNat% "packed/p215/b.bin"
def rawP : Nat := angleNat% "packed/p215/p.bin"
def rawMu : Nat := angleNat% "packed/p215/mu.bin"

def trial := piece 591 26 577 573 259040841 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨373796718014074171921571514202583619773548165292165923034872787104099514024108353238313193490134856894660600960,529740924085349262233553002335087895237494777963257074113795343660034673515310626289657625998218604270534052395200480,7793338713131424096590571067281476644809272804865389442854287135552670247272751126814732772973004800752589433522592925528756992⟩
theorem actual : trial.Checks (limits.errors 703 591) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P215

namespace P214
def rawL : Nat := angleNat% "packed/p214/l.bin"
def rawR : Nat := angleNat% "packed/p214/r.bin"
def rawQ : Nat := angleNat% "packed/p214/q.bin"
def rawB : Nat := angleNat% "packed/p214/b.bin"
def rawP : Nat := angleNat% "packed/p214/p.bin"
def rawMu : Nat := angleNat% "packed/p214/mu.bin"

def trial := piece 599 28 583 577 254449367 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨139396315215601650411465780555503321822745366171641600151037324081124137084343175110701632317383592406326862592,203289580311910352660442497421613805917751845218878011185210596377020201298555278651002656881408876835151735284078272,5503363175134465772374482950222670086681957196153961403353116933699941563111946933968534077763386831514964534677222826239510016⟩
theorem actual : trial.Checks (limits.errors 703 599) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P214

namespace P213
def rawL : Nat := angleNat% "packed/p213/l.bin"
def rawR : Nat := angleNat% "packed/p213/r.bin"
def rawQ : Nat := angleNat% "packed/p213/q.bin"
def rawB : Nat := angleNat% "packed/p213/b.bin"
def rawP : Nat := angleNat% "packed/p213/p.bin"
def rawMu : Nat := angleNat% "packed/p213/mu.bin"

def trial := piece 599 28 586 583 249885864 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨243449798625771339162401630203610926431779622331211898339594466147108452867650298156242343379052736438374167552,356044648067104964539432949205797666756697128021901152953074699221104589978606792256933369172601560467187453059148544,3904477673425295892563490645682015557398675933660415498444993960591242154974052574536002518356380050810182169233172224205207552⟩
theorem actual : trial.Checks (limits.errors 703 599) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P213

end MigrationWitness
