import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P018
def rawL : Nat := angleNat% "packed/p018/l.bin"
def rawR : Nat := angleNat% "packed/p018/r.bin"
def rawQ : Nat := angleNat% "packed/p018/q.bin"
def rawB : Nat := angleNat% "packed/p018/b.bin"
def rawP : Nat := angleNat% "packed/p018/p.bin"
def rawMu : Nat := angleNat% "packed/p018/mu.bin"

def trial := piece 2239 48 2123 2124 809164 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨353946562080069321394801821636812609100849034929054483695759994023380691508618810176739162662400,6928355075898577815665419743842374944148410357708488145125564190566340928212560052653402080806552860608,16801672043885082183616461924848069450341101458244555875909709747500763857288560636992559140727438060723194622976⟩
theorem actual : trial.Checks (limits.errors 703 2239) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P018

end MigrationWitness
