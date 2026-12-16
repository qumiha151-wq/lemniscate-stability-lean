import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P071
def rawL : Nat := angleNat% "packed/p071/l.bin"
def rawR : Nat := angleNat% "packed/p071/r.bin"
def rawQ : Nat := angleNat% "packed/p071/q.bin"
def rawB : Nat := angleNat% "packed/p071/b.bin"
def rawP : Nat := angleNat% "packed/p071/p.bin"
def rawMu : Nat := angleNat% "packed/p071/mu.bin"

def trial := piece 1671 38 1641 1635 11871943 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨150154338595519929951518302139459624743909888768417753404903910337569410577262325234355024534622553984,1696007466059693847585781415596682618119995574254598203672097603350297395566155801136127942354800378031598336,625987902780958749315707791784207994969470329763564361419480563988288110909014626270704911252593326039836175877580032⟩
theorem actual : trial.Checks (limits.errors 703 1671) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P071

namespace P070
def rawL : Nat := angleNat% "packed/p070/l.bin"
def rawR : Nat := angleNat% "packed/p070/r.bin"
def rawQ : Nat := angleNat% "packed/p070/q.bin"
def rawB : Nat := angleNat% "packed/p070/b.bin"
def rawP : Nat := angleNat% "packed/p070/p.bin"
def rawMu : Nat := angleNat% "packed/p070/mu.bin"

def trial := piece 1679 38 1648 1641 11546332 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨137376894320926313255807237987773302306603634902761126239163305037530228681458214849804579716851606528,1566035655700002468656323593366398595866161730503207340028028725732637770526641368239023389548321649468075104,618470661224660853859605007757981434798724048538388426590220121516056415152595434358815903736365171345798281126817792⟩
theorem actual : trial.Checks (limits.errors 703 1679) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P070

end MigrationWitness
