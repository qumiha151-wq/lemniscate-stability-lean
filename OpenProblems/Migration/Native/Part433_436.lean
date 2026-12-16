import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P436
def rawL : Nat := angleNat% "packed/p436/l.bin"
def rawR : Nat := angleNat% "packed/p436/r.bin"
def rawQ : Nat := angleNat% "packed/p436/q.bin"
def rawB : Nat := angleNat% "packed/p436/b.bin"
def rawP : Nat := angleNat% "packed/p436/p.bin"
def rawMu : Nat := angleNat% "packed/p436/mu.bin"

def trial := piece 191 24 177 172 12186184022 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3380500260487408136033746510720843028705836130333228211301403356258725211387735553231953901692171992564137204929058151581312,456432060204870027779962707165206001009543341168527074180940329463957966084732246551254387228349980575392879521676714046257378848,18447861863915333216488147354752540154165934407973516017641004312596425047652201700800086103664846958516715620423976799839730961422869461112832⟩
theorem actual : trial.Checks (limits.errors 703 191) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P436

namespace P435
def rawL : Nat := angleNat% "packed/p435/l.bin"
def rawR : Nat := angleNat% "packed/p435/r.bin"
def rawQ : Nat := angleNat% "packed/p435/q.bin"
def rawB : Nat := angleNat% "packed/p435/b.bin"
def rawP : Nat := angleNat% "packed/p435/p.bin"
def rawMu : Nat := angleNat% "packed/p435/mu.bin"

def trial := piece 191 22 180 177 11372325666 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨14286824509463077527123951963333836847661785638984109907368396656370901993171949752309858379221079450186883548891771221475072,1998312123285539334906636524367605864727033095323062229656436143121556398025966122198030324645065174067279912930447706127501446464,14287478100738122841876957650750760343228901822481772432831754334606215738375681080399956485726017324301405730323268922897776090161701473789440⟩
theorem actual : trial.Checks (limits.errors 703 191) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P435

namespace P434
def rawL : Nat := angleNat% "packed/p434/l.bin"
def rawR : Nat := angleNat% "packed/p434/r.bin"
def rawQ : Nat := angleNat% "packed/p434/q.bin"
def rawB : Nat := angleNat% "packed/p434/b.bin"
def rawP : Nat := angleNat% "packed/p434/p.bin"
def rawMu : Nat := angleNat% "packed/p434/mu.bin"

def trial := piece 191 22 182 180 10765074227 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨44560018904261253240210427224681949440732115078156205690118265626920651963356978835846233826400603069101394481477390459573376,6333461701345436087016237110516471161273738098518090199258906494367621942756292028885679124695088212628394693089784377425345476480,16303395449714711956470388581232199586632564232721956901685207677781701683329535646383732076598341801026489982863440739113084124948241110376448⟩
theorem actual : trial.Checks (limits.errors 703 191) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P434

namespace P433
def rawL : Nat := angleNat% "packed/p433/l.bin"
def rawR : Nat := angleNat% "packed/p433/r.bin"
def rawQ : Nat := angleNat% "packed/p433/q.bin"
def rawB : Nat := angleNat% "packed/p433/b.bin"
def rawP : Nat := angleNat% "packed/p433/p.bin"
def rawMu : Nat := angleNat% "packed/p433/mu.bin"

def trial := piece 191 22 185 182 10316623885 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨108214238855101132494027660479862532179203636169692743447311333973408983982628067088059850089162653586031419063383516403800064,15522495029729259342589419130384513411855579456812275025421516884285601244319174235009922432879245207113278847139661006250445923648,15645803623927639972103700611980531587084905101965182911013527492814429669950487547764489322089881279307742745619057054416209582537894478808320⟩
theorem actual : trial.Checks (limits.errors 703 191) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P433

end MigrationWitness
