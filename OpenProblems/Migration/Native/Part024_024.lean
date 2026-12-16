import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P024
def rawL : Nat := angleNat% "packed/p024/l.bin"
def rawR : Nat := angleNat% "packed/p024/r.bin"
def rawQ : Nat := angleNat% "packed/p024/q.bin"
def rawB : Nat := angleNat% "packed/p024/b.bin"
def rawP : Nat := angleNat% "packed/p024/p.bin"
def rawMu : Nat := angleNat% "packed/p024/mu.bin"

def trial := piece 2215 48 2129 2141 2113108 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8706137983885614033800758800385076600362060370152126116341327416286871835856781879361819751643776,176739127384484624772934641998074251645271897607975982810793368220839765837069296195615465150699880535360,107507990335256881125621103337555073510516564310078732729460011182853945494927734651603843095088918291520243745792⟩
theorem actual : trial.Checks (limits.errors 703 2215) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P024

end MigrationWitness
