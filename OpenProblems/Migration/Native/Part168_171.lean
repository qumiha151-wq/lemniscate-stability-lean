import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P171
def rawL : Nat := angleNat% "packed/p171/l.bin"
def rawR : Nat := angleNat% "packed/p171/r.bin"
def rawQ : Nat := angleNat% "packed/p171/q.bin"
def rawB : Nat := angleNat% "packed/p171/b.bin"
def rawP : Nat := angleNat% "packed/p171/p.bin"
def rawMu : Nat := angleNat% "packed/p171/mu.bin"

def trial := piece 783 30 768 761 122381579 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨209462987667497700917189513715864938979547665950680477600469316889771140023067643202402998131189945814231424,516774151510307453985281509549886237000381726581227625126387427438369560207907116805383206262236075005706542365792,3375612572526297100797874819375699261327172562834922771675476509488790950023291822856219973071073505585347003360427606558720⟩
theorem actual : trial.Checks (limits.errors 703 783) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P171

namespace P170
def rawL : Nat := angleNat% "packed/p170/l.bin"
def rawR : Nat := angleNat% "packed/p170/r.bin"
def rawQ : Nat := angleNat% "packed/p170/q.bin"
def rawB : Nat := angleNat% "packed/p170/b.bin"
def rawP : Nat := angleNat% "packed/p170/p.bin"
def rawMu : Nat := angleNat% "packed/p170/mu.bin"

def trial := piece 783 30 772 768 120250986 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨428613422303118104770437883916280217600540325726643405479548632965597089548581110679151416751072998030074752,1064391476725654638351203567911059006631880726238451093893552043562317979652025817799444765860764560940473073909472,2645332111733921840119559813721242878225216823113946308929441541386944128348495140158452815198664270115724883592169106627072⟩
theorem actual : trial.Checks (limits.errors 703 783) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P170

namespace P169
def rawL : Nat := angleNat% "packed/p169/l.bin"
def rawR : Nat := angleNat% "packed/p169/r.bin"
def rawQ : Nat := angleNat% "packed/p169/q.bin"
def rawB : Nat := angleNat% "packed/p169/b.bin"
def rawP : Nat := angleNat% "packed/p169/p.bin"
def rawMu : Nat := angleNat% "packed/p169/mu.bin"

def trial := piece 791 30 774 772 118175029 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨221511894326320679716551188285864447086197166773722236056996269395759189189372745801680583267315521828997504,556597444096555694322860699810180686062513103943430543089644359317402828669401607965043228228579094964885176823936,3024996275869712941536180954888644794059887179466106621934075281338911425446055122092976950806933052330569808477961861218304⟩
theorem actual : trial.Checks (limits.errors 703 791) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P169

namespace P168
def rawL : Nat := angleNat% "packed/p168/l.bin"
def rawR : Nat := angleNat% "packed/p168/r.bin"
def rawQ : Nat := angleNat% "packed/p168/q.bin"
def rawB : Nat := angleNat% "packed/p168/b.bin"
def rawP : Nat := angleNat% "packed/p168/p.bin"
def rawMu : Nat := angleNat% "packed/p168/mu.bin"

def trial := piece 799 30 784 774 116154949 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨139175007893086312659027369304594975151601132392548235671344587397716395262657419849389102419625989283727488,356980894718545581114260839302537219901789797677268535678186970953050881912766006146156272316432406170747320217088,2605585129268337504674347557951598429493404841539380977884584906138306431710190198847272299756308015776960209445806386493184⟩
theorem actual : trial.Checks (limits.errors 703 799) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P168

end MigrationWitness
