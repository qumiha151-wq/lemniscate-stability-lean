import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P185
def rawL : Nat := angleNat% "packed/p185/l.bin"
def rawR : Nat := angleNat% "packed/p185/r.bin"
def rawQ : Nat := angleNat% "packed/p185/q.bin"
def rawB : Nat := angleNat% "packed/p185/b.bin"
def rawP : Nat := angleNat% "packed/p185/p.bin"
def rawMu : Nat := angleNat% "packed/p185/mu.bin"

def trial := piece 711 28 699 695 155355111 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6290076261216951309440338798776908437869741054138596247278082769605477074537823656255276218165908300349879296,12946751070464094246917337239077351615514999359023172515551926208656759626526379354674260156009824068467834418273792,57880919756414120510869048862225004423824693276717126538659332926883144372377454631916762652490460523569439173546686597155072⟩
theorem actual : trial.Checks (limits.errors 703 711) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P185

namespace P184
def rawL : Nat := angleNat% "packed/p184/l.bin"
def rawR : Nat := angleNat% "packed/p184/r.bin"
def rawQ : Nat := angleNat% "packed/p184/q.bin"
def rawB : Nat := angleNat% "packed/p184/b.bin"
def rawP : Nat := angleNat% "packed/p184/p.bin"
def rawMu : Nat := angleNat% "packed/p184/mu.bin"

def trial := piece 719 28 706 699 152790340 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2829845373358926235947901163467977397789610977226039114058193662195350369715059555862719644077775847906636032,5955611346361243244820868358755864392982220533535246092995097618701922426982600244067013708988522226400096703276256,41618925550947044766925332245260953267450785408976723441444523767486259592179501825792822203957350681362630779075987213785088⟩
theorem actual : trial.Checks (limits.errors 703 719) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P184

namespace P183
def rawL : Nat := angleNat% "packed/p183/l.bin"
def rawR : Nat := angleNat% "packed/p183/r.bin"
def rawQ : Nat := angleNat% "packed/p183/q.bin"
def rawB : Nat := angleNat% "packed/p183/b.bin"
def rawP : Nat := angleNat% "packed/p183/p.bin"
def rawMu : Nat := angleNat% "packed/p183/mu.bin"

def trial := piece 727 28 709 706 150200766 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1277678559028320831659963463693619541889439658748416199180108860173898960673172811190057080670735634068931328,2733362471022019095509533969127662948684075430504527924336627091565352712901889347470717669039887631302484217738016,29787049463092798075669761652574592606574169401233202144638300527366926051852150850096527098260318001931612095959102006931456⟩
theorem actual : trial.Checks (limits.errors 703 727) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P183

namespace P182
def rawL : Nat := angleNat% "packed/p182/l.bin"
def rawR : Nat := angleNat% "packed/p182/r.bin"
def rawQ : Nat := angleNat% "packed/p182/q.bin"
def rawB : Nat := angleNat% "packed/p182/b.bin"
def rawP : Nat := angleNat% "packed/p182/p.bin"
def rawMu : Nat := angleNat% "packed/p182/mu.bin"

def trial := piece 727 28 713 709 147688606 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2199043795501793552983630025618234769670608369720744616122296896526735638469981325458309354016957243601653760,4722347017022657259163481988114406128440723221963386335512068707062325767213903967482188875122277047940144758347168,27775172644290788022957881179300706215260841175835720543376352172390463014284449510228846229353637006298077323977117670783488⟩
theorem actual : trial.Checks (limits.errors 703 727) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P182

namespace P181
def rawL : Nat := angleNat% "packed/p181/l.bin"
def rawR : Nat := angleNat% "packed/p181/r.bin"
def rawQ : Nat := angleNat% "packed/p181/q.bin"
def rawB : Nat := angleNat% "packed/p181/b.bin"
def rawP : Nat := angleNat% "packed/p181/p.bin"
def rawMu : Nat := angleNat% "packed/p181/mu.bin"

def trial := piece 735 28 715 713 145236547 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1072953602681146362475396768829069822581071219412254203084643547515909828747425808634302212642168264607062784,2340414210735817900484425758518054763059780425472070772249698966336493596670762299342341694368246724443189135619456,29149284432906732199747544327420389023432804921695154356220169612225637510183349868663281316746048712842422690330832590190848⟩
theorem actual : trial.Checks (limits.errors 703 735) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P181

end MigrationWitness
