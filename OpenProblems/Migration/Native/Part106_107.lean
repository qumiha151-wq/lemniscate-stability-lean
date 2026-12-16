import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P107
def rawL : Nat := angleNat% "packed/p107/l.bin"
def rawR : Nat := angleNat% "packed/p107/r.bin"
def rawQ : Nat := angleNat% "packed/p107/q.bin"
def rawB : Nat := angleNat% "packed/p107/b.bin"
def rawP : Nat := angleNat% "packed/p107/p.bin"
def rawMu : Nat := angleNat% "packed/p107/mu.bin"

def trial := piece 1375 38 1363 1364 21950268 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨263348654581342597269143724051405895132877232818588865259235760768081742826206841593319262676285262240768,2060080593051668710706471436950965465338105345250068089742843701618157288771405984352971757926893423890471032512,309944162412183265570208985672574836179404910277381105942947789684317194367586253259169293332193405123821074826043301888⟩
theorem actual : trial.Checks (limits.errors 703 1375) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P107

namespace P106
def rawL : Nat := angleNat% "packed/p106/l.bin"
def rawR : Nat := angleNat% "packed/p106/r.bin"
def rawQ : Nat := angleNat% "packed/p106/q.bin"
def rawB : Nat := angleNat% "packed/p106/b.bin"
def rawP : Nat := angleNat% "packed/p106/p.bin"
def rawMu : Nat := angleNat% "packed/p106/mu.bin"

def trial := piece 1383 38 1351 1363 21927302 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨51735536237552221200875846558703605894534646748733642143341687019557081621525035307565545150377825453312,411768924037974315160382151992068997260163211689915535314632780090380007740965166284456443840260102229333846528,190852284170891562885031327066031991020040782108860319696890396926849129890691103109834841612782386195014180344823043072⟩
theorem actual : trial.Checks (limits.errors 703 1383) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P106

end MigrationWitness
