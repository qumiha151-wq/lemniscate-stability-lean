import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P061
def rawL : Nat := angleNat% "packed/p061/l.bin"
def rawR : Nat := angleNat% "packed/p061/r.bin"
def rawQ : Nat := angleNat% "packed/p061/q.bin"
def rawB : Nat := angleNat% "packed/p061/b.bin"
def rawP : Nat := angleNat% "packed/p061/p.bin"
def rawMu : Nat := angleNat% "packed/p061/mu.bin"

def trial := piece 1895 38 1841 1809 8990519 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4562967011347626493191367982648894433106259619935000721188526454480108797671798835805587176379286784,64100407794754686352476152992677228263854195266798212016926772761638404021035602567552443378084032847856928,104514485165549302452998634196307098623551188096180750202171750002794998525298401583602907593749914650918855411684864⟩
theorem actual : trial.Checks (limits.errors 703 1895) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P061

namespace P060
def rawL : Nat := angleNat% "packed/p060/l.bin"
def rawR : Nat := angleNat% "packed/p060/r.bin"
def rawQ : Nat := angleNat% "packed/p060/q.bin"
def rawB : Nat := angleNat% "packed/p060/b.bin"
def rawP : Nat := angleNat% "packed/p060/p.bin"
def rawMu : Nat := angleNat% "packed/p060/mu.bin"

def trial := piece 1919 38 1872 1841 8749459 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8642801598806868642339168559080096825127130273306759620897150638081958893341011845433441990630540416,125228050563770641541927115142075746914681553343522497129176790358390991215545932721778858573335783943232384,112863407837144248589591582311260776898678944617802482949575133407392209246288163638074787072913745719451265850581248⟩
theorem actual : trial.Checks (limits.errors 703 1919) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P060

end MigrationWitness
