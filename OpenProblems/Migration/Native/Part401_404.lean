import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P404
def rawL : Nat := angleNat% "packed/p404/l.bin"
def rawR : Nat := angleNat% "packed/p404/r.bin"
def rawQ : Nat := angleNat% "packed/p404/q.bin"
def rawB : Nat := angleNat% "packed/p404/b.bin"
def rawP : Nat := angleNat% "packed/p404/p.bin"
def rawMu : Nat := angleNat% "packed/p404/mu.bin"

def trial := piece 223 20 213 212 6933390905 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨350000887008320702405779356466289052801800602693853845183195704336542607946969253261868101033686686630502014919500026480000,70224605894206724306460961692725798778890898018167152731103141088942264212485322487360665835349800023607602781414629661075611776,122349669136956058610398299949260583885082771746860720380634284231400614598867176393518868863614199740033738387306682513740473890613308702208⟩
theorem actual : trial.Checks (limits.errors 703 223) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P404

namespace P403
def rawL : Nat := angleNat% "packed/p403/l.bin"
def rawR : Nat := angleNat% "packed/p403/r.bin"
def rawQ : Nat := angleNat% "packed/p403/q.bin"
def rawB : Nat := angleNat% "packed/p403/b.bin"
def rawP : Nat := angleNat% "packed/p403/p.bin"
def rawMu : Nat := angleNat% "packed/p403/mu.bin"

def trial := piece 223 20 213 213 6845662516 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨443258300343949287877865392966753360682957386279393812164891145757816089022747654796853424600592302349739705253620891388928,88268274106905209779389277532827173305019497998462216884712273533771256429131379130751996712277162363106737043976905316771233440,133375014528443126718411103822933043800665901903469268105567865949949231282888695356212584321668009708667475770320721784203311617562894379008⟩
theorem actual : trial.Checks (limits.errors 703 223) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P403

namespace P402
def rawL : Nat := angleNat% "packed/p402/l.bin"
def rawR : Nat := angleNat% "packed/p402/r.bin"
def rawQ : Nat := angleNat% "packed/p402/q.bin"
def rawB : Nat := angleNat% "packed/p402/b.bin"
def rawP : Nat := angleNat% "packed/p402/p.bin"
def rawMu : Nat := angleNat% "packed/p402/mu.bin"

def trial := piece 223 20 215 213 6760770310 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨540576238171147538952187382286961636687169337310058121198890851604507305994431063199655334363742634538593652657242764739840,109369120203766881612527023179514918421410733217650095144414739466147665531936107638492020419687828972599818521862732126522399424,115698054017351929296073408252266989204434714237464713484950083577105347697161384696061646366945248313146909237899111296991763424501785791488⟩
theorem actual : trial.Checks (limits.errors 703 223) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P402

namespace P401
def rawL : Nat := angleNat% "packed/p401/l.bin"
def rawR : Nat := angleNat% "packed/p401/r.bin"
def rawQ : Nat := angleNat% "packed/p401/q.bin"
def rawB : Nat := angleNat% "packed/p401/b.bin"
def rawP : Nat := angleNat% "packed/p401/p.bin"
def rawMu : Nat := angleNat% "packed/p401/mu.bin"

def trial := piece 223 20 216 215 6678859389 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨641339707793916688477719796368622388335174619900180900979694490985085143762053091504389377909187125282063453422143174640640,130187926400893289121859908435266913820521703456322820474848648189016485098545712776373627735984241555465861590931113539856510976,72049299030628823800016510515080442121298841205358313027178071771317802725426084653554209757512954479225077896397456819464311855057999118848⟩
theorem actual : trial.Checks (limits.errors 703 223) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P401

end MigrationWitness
