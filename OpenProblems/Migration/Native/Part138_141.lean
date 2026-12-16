import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P141
def rawL : Nat := angleNat% "packed/p141/l.bin"
def rawR : Nat := angleNat% "packed/p141/r.bin"
def rawQ : Nat := angleNat% "packed/p141/q.bin"
def rawB : Nat := angleNat% "packed/p141/b.bin"
def rawP : Nat := angleNat% "packed/p141/p.bin"
def rawMu : Nat := angleNat% "packed/p141/mu.bin"

def trial := piece 983 34 962 955 71944294 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1858760096310527571396077796610446723055905770839830047845741644228395851098451198859271010186278088088832,7203849261938712791608586543256433134528028128432424581916093556773589697357152797458864804186224377192318469440,31250580981259698944845500166203289890086134298001865390187676523731351014646511368019841338512740862759841552387058846208⟩
theorem actual : trial.Checks (limits.errors 703 983) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P141

namespace P140
def rawL : Nat := angleNat% "packed/p140/l.bin"
def rawR : Nat := angleNat% "packed/p140/r.bin"
def rawQ : Nat := angleNat% "packed/p140/q.bin"
def rawB : Nat := angleNat% "packed/p140/b.bin"
def rawP : Nat := angleNat% "packed/p140/p.bin"
def rawMu : Nat := angleNat% "packed/p140/mu.bin"

def trial := piece 983 34 966 962 70181950 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4383648895031534008364510428629508666279068682913895314056797444405562922456488467108348546542845528407168,17060199112255945107323413940528749947708275915802224368081951871622542598162667342879246908672003158701218987392,33944056609257442572620481524715282595469267570503512823018396849761868909917977816956842089157218904570184553220689021952⟩
theorem actual : trial.Checks (limits.errors 703 983) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P140

namespace P139
def rawL : Nat := angleNat% "packed/p139/l.bin"
def rawR : Nat := angleNat% "packed/p139/r.bin"
def rawQ : Nat := angleNat% "packed/p139/q.bin"
def rawB : Nat := angleNat% "packed/p139/b.bin"
def rawP : Nat := angleNat% "packed/p139/p.bin"
def rawMu : Nat := angleNat% "packed/p139/mu.bin"

def trial := piece 991 34 973 966 68515318 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3630785313405551759681191616025044352570971576908092743557189918196260550388759672201428488122595014848128,14368704665198223264510752559083001574438830897158520655894376560987115975441621677045069524316959530726889577184,37236682031795282752268561316511875659567201240678440411310413055665698833277036276531585720854454036532062579345913657344⟩
theorem actual : trial.Checks (limits.errors 703 991) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P139

namespace P138
def rawL : Nat := angleNat% "packed/p138/l.bin"
def rawR : Nat := angleNat% "packed/p138/r.bin"
def rawQ : Nat := angleNat% "packed/p138/q.bin"
def rawB : Nat := angleNat% "packed/p138/b.bin"
def rawP : Nat := angleNat% "packed/p138/p.bin"
def rawMu : Nat := angleNat% "packed/p138/mu.bin"

def trial := piece 1007 34 985 973 66846289 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1149290150319358729146020896117954387134485152804630728321550238744176875097018184908324916877426330785280,4677087370955601344588182795506860589242683585181749312876279293554184785700111140105730774613865277624426129088,25756764825452193225305995387892753846432163142429868310018908132121597771105686260215381210338555177305420184293695376128⟩
theorem actual : trial.Checks (limits.errors 703 1007) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P138

end MigrationWitness
