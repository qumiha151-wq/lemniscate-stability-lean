import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P226
def rawL : Nat := angleNat% "packed/p226/l.bin"
def rawR : Nat := angleNat% "packed/p226/r.bin"
def rawQ : Nat := angleNat% "packed/p226/q.bin"
def rawB : Nat := angleNat% "packed/p226/b.bin"
def rawP : Nat := angleNat% "packed/p226/p.bin"
def rawMu : Nat := angleNat% "packed/p226/mu.bin"

def trial := piece 559 26 544 539 317801255 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨845586613558724523464423571204144980547383097936071636662338909545704971274149067852990050399057727730451910528,1083592917351005537146036595404856328699805770356731259036594143225304674624367094957444675394041707490657501773129664,32868362794773687126329152157537064174032488708265685094704695561844389429112972689953594846504857166251620317453224117196557056⟩
theorem actual : trial.Checks (limits.errors 703 559) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P226

namespace P225
def rawL : Nat := angleNat% "packed/p225/l.bin"
def rawR : Nat := angleNat% "packed/p225/r.bin"
def rawQ : Nat := angleNat% "packed/p225/q.bin"
def rawB : Nat := angleNat% "packed/p225/b.bin"
def rawP : Nat := angleNat% "packed/p225/p.bin"
def rawMu : Nat := angleNat% "packed/p225/mu.bin"

def trial := piece 559 26 546 544 312546136 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1305962670572763905800205128257649434902750659486233215293263615426551369677617120119206400680671776784162748160,1666863383081694074147436346257761533077773134002641016474366677875223264279737832710962548060224660529876058454484224,24863769097072657297984689699569199409455554336513769958928314261980818756269416689506662948255832497342659109181678710949359616⟩
theorem actual : trial.Checks (limits.errors 703 559) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P225

namespace P224
def rawL : Nat := angleNat% "packed/p224/l.bin"
def rawR : Nat := angleNat% "packed/p224/r.bin"
def rawQ : Nat := angleNat% "packed/p224/q.bin"
def rawB : Nat := angleNat% "packed/p224/b.bin"
def rawP : Nat := angleNat% "packed/p224/p.bin"
def rawMu : Nat := angleNat% "packed/p224/mu.bin"

def trial := piece 559 26 548 546 306738223 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2095459537131144304266055243196302484112941952839499952859356713822295729265921649117426077071314374940727300992,2680989115904046777414054221722945031626428494042550450296766983832511094336094089829770626096040919632602022789367648,24421943836005119763920004931723818156528405245906373171642529336015297846917858970664470154114338198173715383738133564019881216⟩
theorem actual : trial.Checks (limits.errors 703 559) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P224

namespace P223
def rawL : Nat := angleNat% "packed/p223/l.bin"
def rawR : Nat := angleNat% "packed/p223/r.bin"
def rawQ : Nat := angleNat% "packed/p223/q.bin"
def rawB : Nat := angleNat% "packed/p223/b.bin"
def rawP : Nat := angleNat% "packed/p223/p.bin"
def rawMu : Nat := angleNat% "packed/p223/mu.bin"

def trial := piece 567 26 550 548 300818377 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨634037695032530889468415098628291788277620905798680335627845429227590528854179180769457830818476629931900706688,832243687681353179349730099455995334688877466264397071426341922346131166788895825593372907891020932977571451316724704,26403310969757106813980658477949892804560352846494978810530683613603890647742294962963980905669458228527422272695656786871260416⟩
theorem actual : trial.Checks (limits.errors 703 567) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P223

namespace P222
def rawL : Nat := angleNat% "packed/p222/l.bin"
def rawR : Nat := angleNat% "packed/p222/r.bin"
def rawQ : Nat := angleNat% "packed/p222/q.bin"
def rawB : Nat := angleNat% "packed/p222/b.bin"
def rawP : Nat := angleNat% "packed/p222/p.bin"
def rawMu : Nat := angleNat% "packed/p222/mu.bin"

def trial := piece 567 26 557 550 295131640 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1025273774540628585106569887298049732773060546269938669385427389537392208129386615694946016787105800990662782336,1350746608750454378529721706248735615623547575313759181433178347134011272702841976780893953480923580819615160346645728,19141535182790273417938123571234381567598839517227368996533297904062779220434408706450394472838351748796501863128265499087933440⟩
theorem actual : trial.Checks (limits.errors 703 567) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P222

namespace P221
def rawL : Nat := angleNat% "packed/p221/l.bin"
def rawR : Nat := angleNat% "packed/p221/r.bin"
def rawQ : Nat := angleNat% "packed/p221/q.bin"
def rawB : Nat := angleNat% "packed/p221/b.bin"
def rawP : Nat := angleNat% "packed/p221/p.bin"
def rawMu : Nat := angleNat% "packed/p221/mu.bin"

def trial := piece 575 26 558 557 289526879 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨360015764823519055534321391992825137909282465541596530050696067232746104220681887723515120381708015868548386048,482138734096064142880452985672490154927075965050018786085549291069270479421356557624172861502888752679469319168807776,11236908283936949421661816985086746517629907790190163688014289145051416401850842110344433041107046685616754996642270797511709184⟩
theorem actual : trial.Checks (limits.errors 703 575) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P221

namespace P220
def rawL : Nat := angleNat% "packed/p220/l.bin"
def rawR : Nat := angleNat% "packed/p220/r.bin"
def rawQ : Nat := angleNat% "packed/p220/q.bin"
def rawB : Nat := angleNat% "packed/p220/b.bin"
def rawP : Nat := angleNat% "packed/p220/p.bin"
def rawMu : Nat := angleNat% "packed/p220/mu.bin"

def trial := piece 575 26 560 558 284140022 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨570933478425356909756291666752057184227306606244013354432013378108897954097290204247730630917649186377999367168,769799347367736728440148613685222834394761151466695026659920942109454204169553357756621867455404081072848226784009504,13754727932346798149784945028137839859177184872396232166225536492673031413258522245293340846371170687618380039171929729400574464⟩
theorem actual : trial.Checks (limits.errors 703 575) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P220

end MigrationWitness
