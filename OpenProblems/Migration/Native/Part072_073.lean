import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P073
def rawL : Nat := angleNat% "packed/p073/l.bin"
def rawR : Nat := angleNat% "packed/p073/r.bin"
def rawQ : Nat := angleNat% "packed/p073/q.bin"
def rawB : Nat := angleNat% "packed/p073/b.bin"
def rawP : Nat := angleNat% "packed/p073/p.bin"
def rawMu : Nat := angleNat% "packed/p073/mu.bin"

def trial := piece 1655 38 1630 1618 12568184 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨224829835347679711906588661727083496015039294896605208719044871574052304947418014366524389157951903616,2502108947281591355493316102219880995151662571010526584837641681304145990459693528754507905237663394107294848,918751106784108173620143276740467480655279720134975809698529213823701222527540043566814932974692845915830517844942848⟩
theorem actual : trial.Checks (limits.errors 703 1655) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P073

namespace P072
def rawL : Nat := angleNat% "packed/p072/l.bin"
def rawR : Nat := angleNat% "packed/p072/r.bin"
def rawQ : Nat := angleNat% "packed/p072/q.bin"
def rawB : Nat := angleNat% "packed/p072/b.bin"
def rawP : Nat := angleNat% "packed/p072/p.bin"
def rawMu : Nat := angleNat% "packed/p072/mu.bin"

def trial := piece 1663 38 1635 1630 12212288 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨177027991896602780573452678486595401258841074164978396493980111242059981946845506253520133435914571776,1984834434441070256919012315995425232121069547188781389638246885570709779283628279339272903565299111830015584,624594305271677941199153261740151126042446013806284012785311388642498059785464091237730374774607609977191124527333376⟩
theorem actual : trial.Checks (limits.errors 703 1663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P072

end MigrationWitness
