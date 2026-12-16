import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P041
def rawL : Nat := angleNat% "packed/p041/l.bin"
def rawR : Nat := angleNat% "packed/p041/r.bin"
def rawQ : Nat := angleNat% "packed/p041/q.bin"
def rawB : Nat := angleNat% "packed/p041/b.bin"
def rawP : Nat := angleNat% "packed/p041/p.bin"
def rawMu : Nat := angleNat% "packed/p041/mu.bin"

def trial := piece 2183 40 2088 2075 5229663 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨26184659015927983924202113020457038539522901386299880245317841331008813520280660825976188904782208,498473889525604365436420484929103789349869559263113011563102108732515726658468477602434158833340820958272,3957884540711552856747334659377815224325105447366561729145225895101249837543410921965412705726611007360099495760896⟩
theorem actual : trial.Checks (limits.errors 703 2183) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P041

end MigrationWitness
