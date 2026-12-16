import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P133
def rawL : Nat := angleNat% "packed/p133/l.bin"
def rawR : Nat := angleNat% "packed/p133/r.bin"
def rawQ : Nat := angleNat% "packed/p133/q.bin"
def rawB : Nat := angleNat% "packed/p133/b.bin"
def rawP : Nat := angleNat% "packed/p133/p.bin"
def rawMu : Nat := angleNat% "packed/p133/mu.bin"

def trial := piece 1047 34 1026 1015 59225962 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨567664009865971000241808686623417695860092558292353411598415807995396964781893702103798221522013519494144,2496190739825580759032878201505793640493980281480013679305624354613000300609518002431179843920729540406090201536,9346878143597628112623281866305933944272420720329291849903527819360295939132974348041596243669670133150370081061028940288⟩
theorem actual : trial.Checks (limits.errors 703 1047) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P133

namespace P132
def rawL : Nat := angleNat% "packed/p132/l.bin"
def rawR : Nat := angleNat% "packed/p132/r.bin"
def rawQ : Nat := angleNat% "packed/p132/q.bin"
def rawB : Nat := angleNat% "packed/p132/b.bin"
def rawP : Nat := angleNat% "packed/p132/p.bin"
def rawMu : Nat := angleNat% "packed/p132/mu.bin"

def trial := piece 1063 36 1036 1026 57783328 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨340564976096367119184009707593752561898122730375153050366909490631312779940805854469489624319104895918336,1516916291364811734804046278277005506939767908872441354697348798426850759474407522802667796069674422301346633696,8820238432692214927005182196011261851770238192331907402780139039530040021489293831432675777897210193770052513784996085760⟩
theorem actual : trial.Checks (limits.errors 703 1063) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P132

namespace P131
def rawL : Nat := angleNat% "packed/p131/l.bin"
def rawR : Nat := angleNat% "packed/p131/r.bin"
def rawQ : Nat := angleNat% "packed/p131/q.bin"
def rawB : Nat := angleNat% "packed/p131/b.bin"
def rawP : Nat := angleNat% "packed/p131/p.bin"
def rawMu : Nat := angleNat% "packed/p131/mu.bin"

def trial := piece 1071 36 1048 1036 56410228 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨794467699518430926186094283454420703863869162357015401037600411316204681300551183913440520280857184198528,3598599992749389859936679793959419049763344991468186858308934884529844966975888275051426995940642392392215941440,11522632667889069973502015222167257174084142305294744537010156465097019783206482033266964490919523737559051388670256768000⟩
theorem actual : trial.Checks (limits.errors 703 1071) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P131

end MigrationWitness
