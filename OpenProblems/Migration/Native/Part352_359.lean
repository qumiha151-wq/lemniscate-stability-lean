import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P359
def rawL : Nat := angleNat% "packed/p359/l.bin"
def rawR : Nat := angleNat% "packed/p359/r.bin"
def rawQ : Nat := angleNat% "packed/p359/q.bin"
def rawB : Nat := angleNat% "packed/p359/b.bin"
def rawP : Nat := angleNat% "packed/p359/p.bin"
def rawMu : Nat := angleNat% "packed/p359/mu.bin"

def trial := piece 263 22 254 253 4658766298 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨499147150012131177270421790637205574858630030698908332029388718685463146486265284299533475721750546663680709358582316928,138796502620865371283716945589680363020973149122105541749460625322814217937611706452189887589151274278514244812260005632650912,80437889894894246002942390722714684549885160892406415876768643565625553851345980820953299987291564385570523275367790476996121445539624960⟩
theorem actual : trial.Checks (limits.errors 703 263) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P359

namespace P358
def rawL : Nat := angleNat% "packed/p358/l.bin"
def rawR : Nat := angleNat% "packed/p358/r.bin"
def rawQ : Nat := angleNat% "packed/p358/q.bin"
def rawB : Nat := angleNat% "packed/p358/b.bin"
def rawP : Nat := angleNat% "packed/p358/p.bin"
def rawMu : Nat := angleNat% "packed/p358/mu.bin"

def trial := piece 263 22 255 254 4565157211 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨739020617611534638030682374200308523980146184295487254355950500008184759906177141188294267513826230211095139457623918720,205961665481330998517321607375780799161579614112739065864747560989487471135657634196784771764609704613814907004270511242385056,82918502327373511816648548534995550190271790117750242628209163788384895997649198793311277301756554031351706066566497892556051272742547968⟩
theorem actual : trial.Checks (limits.errors 703 263) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P358

namespace P357
def rawL : Nat := angleNat% "packed/p357/l.bin"
def rawR : Nat := angleNat% "packed/p357/r.bin"
def rawQ : Nat := angleNat% "packed/p357/q.bin"
def rawB : Nat := angleNat% "packed/p357/b.bin"
def rawP : Nat := angleNat% "packed/p357/p.bin"
def rawMu : Nat := angleNat% "packed/p357/mu.bin"

def trial := piece 263 22 256 255 4438368147 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1144933826476006445956328262421349346879383078454296848455175215181402020987353231036540258783707331666095102844928118400,317064531839209562520122263153366642878836146458290933697023218564998085402662711996553783935282830349370040449129986503654656,88174931721411483244273336987958789597288644528436211810856611107640164139871893623629798731101026652576144009654448914981196387589029120⟩
theorem actual : trial.Checks (limits.errors 703 263) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P357

namespace P356
def rawL : Nat := angleNat% "packed/p356/l.bin"
def rawR : Nat := angleNat% "packed/p356/r.bin"
def rawQ : Nat := angleNat% "packed/p356/q.bin"
def rawB : Nat := angleNat% "packed/p356/b.bin"
def rawP : Nat := angleNat% "packed/p356/p.bin"
def rawMu : Nat := angleNat% "packed/p356/mu.bin"

def trial := piece 271 22 260 256 4316257871 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨114487748940407416172141818568798051059711511522223436598051565043823081717247745375174334943998356912609128322009377280,33228592634098188523457512447660275175915889703782278509928448625316221612266606014271149372701366078077776424814565413529952,64700054022055559224085943536583684523621985954258048985013603138602536655098160946410769903442731658725264037542014062889957378136696832⟩
theorem actual : trial.Checks (limits.errors 703 271) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P356

namespace P355
def rawL : Nat := angleNat% "packed/p355/l.bin"
def rawR : Nat := angleNat% "packed/p355/r.bin"
def rawQ : Nat := angleNat% "packed/p355/q.bin"
def rawB : Nat := angleNat% "packed/p355/b.bin"
def rawP : Nat := angleNat% "packed/p355/p.bin"
def rawMu : Nat := angleNat% "packed/p355/mu.bin"

def trial := piece 271 22 261 260 4199528067 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨168606286391302001365768203160837086838040077853465668625268899365965167564046063757069133083105113655808924064670325760,49885604658654978208063404710499458176859647627414532649789991515128968728150033468474945976761259978437700165017304679033472,34889343706739087821868870207415765473163789874812958884676826575260796073164619964976258873049200018152407521852205977425170116541011200⟩
theorem actual : trial.Checks (limits.errors 703 271) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P355

namespace P354
def rawL : Nat := angleNat% "packed/p354/l.bin"
def rawR : Nat := angleNat% "packed/p354/r.bin"
def rawQ : Nat := angleNat% "packed/p354/q.bin"
def rawB : Nat := angleNat% "packed/p354/b.bin"
def rawP : Nat := angleNat% "packed/p354/p.bin"
def rawMu : Nat := angleNat% "packed/p354/mu.bin"

def trial := piece 271 22 262 261 4086833121 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨254294892742247667458869843193437370901425436555788918183166968310473895826883389546736907470483413606319457483130177536,74457653101156642659828585529023260726631410493497825814172814464692388433835372111666505079136574383762202863689114737069792,35816913861578778912170564947173241051501440558021392296290240587355411423297010954511137992163185766900952324776840192971991652102131456⟩
theorem actual : trial.Checks (limits.errors 703 271) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P354

namespace P353
def rawL : Nat := angleNat% "packed/p353/l.bin"
def rawR : Nat := angleNat% "packed/p353/r.bin"
def rawQ : Nat := angleNat% "packed/p353/q.bin"
def rawB : Nat := angleNat% "packed/p353/b.bin"
def rawP : Nat := angleNat% "packed/p353/p.bin"
def rawMu : Nat := angleNat% "packed/p353/mu.bin"

def trial := piece 271 22 263 262 3978394120 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨407729906759886523316069899896237155730918034147906769117019519042701385824273791714332544551099524248519276471523768320,119690700615530580422122747447277911288992476475421277816431050479444613481810376768720958125832358526444258356195911023620064,38583439567781413971012105312124612328946530579881458525405140302441025336830916513142070924729580235275685739314345134857554399514855424⟩
theorem actual : trial.Checks (limits.errors 703 271) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P353

namespace P352
def rawL : Nat := angleNat% "packed/p352/l.bin"
def rawR : Nat := angleNat% "packed/p352/r.bin"
def rawQ : Nat := angleNat% "packed/p352/q.bin"
def rawB : Nat := angleNat% "packed/p352/b.bin"
def rawP : Nat := angleNat% "packed/p352/p.bin"
def rawMu : Nat := angleNat% "packed/p352/mu.bin"

def trial := piece 279 22 266 263 3873603728 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨41569876799994919924965457298873481034795665312159968343939003387073358170263912226963082459703502455658550997029150208,12745962163821532123122413489393744771215144318244450791583340144981941118552309632213587653058850154338600962209121715662912,31724170342655077100377363385299173958217550799394354104797370752423615703119465078235778753912297431420837791462704652221850950032822272⟩
theorem actual : trial.Checks (limits.errors 703 279) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P352

end MigrationWitness
