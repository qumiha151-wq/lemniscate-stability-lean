import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P063
def rawL : Nat := angleNat% "packed/p063/l.bin"
def rawR : Nat := angleNat% "packed/p063/r.bin"
def rawQ : Nat := angleNat% "packed/p063/q.bin"
def rawB : Nat := angleNat% "packed/p063/b.bin"
def rawP : Nat := angleNat% "packed/p063/p.bin"
def rawMu : Nat := angleNat% "packed/p063/mu.bin"

def trial := piece 1815 38 1766 1732 9516997 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨9267847888757140468583499892835661534688926307519082572505429642713720289772482607349661551888313600,119491684687125916059447521653820750068543968458642541802343940373661219265776666041756386097785056460533408,166736719691500406899150063862247801155844602236352574288488632420833013694412519051122575395339481132040727170275072⟩
theorem actual : trial.Checks (limits.errors 703 1815) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P063

namespace P062
def rawL : Nat := angleNat% "packed/p062/l.bin"
def rawR : Nat := angleNat% "packed/p062/r.bin"
def rawQ : Nat := angleNat% "packed/p062/q.bin"
def rawB : Nat := angleNat% "packed/p062/b.bin"
def rawP : Nat := angleNat% "packed/p062/p.bin"
def rawMu : Nat := angleNat% "packed/p062/mu.bin"

def trial := piece 1863 38 1809 1766 9247577 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3745194918406002614209726780898747573374342129403732060285753162574081995533952570692686716560639360,50783210214361446040807148327417059152769872198179455101826933949833139716193582103110080551951754764473728,138038059500564504377585183427091680198982780368121071053745943058305388283581259480778286417810280567680345411469312⟩
theorem actual : trial.Checks (limits.errors 703 1863) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P062

end MigrationWitness
