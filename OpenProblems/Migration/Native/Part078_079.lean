import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P079
def rawL : Nat := angleNat% "packed/p079/l.bin"
def rawR : Nat := angleNat% "packed/p079/r.bin"
def rawQ : Nat := angleNat% "packed/p079/q.bin"
def rawB : Nat := angleNat% "packed/p079/b.bin"
def rawP : Nat := angleNat% "packed/p079/p.bin"
def rawMu : Nat := angleNat% "packed/p079/mu.bin"

def trial := piece 1639 38 1614 1620 15051117 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1259751953186119897276945768019916089255202044139137754774667484796466221467605881748371390169272451072,13913116365195448509493828441467853555225311786200476268083078144804960220718084183801848126394247931448009536,2906645892764987343336604768222669021993112510349924034503956151683499868068676484342142527004724188959018279392116480⟩
theorem actual : trial.Checks (limits.errors 703 1639) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P079

namespace P078
def rawL : Nat := angleNat% "packed/p078/l.bin"
def rawR : Nat := angleNat% "packed/p078/r.bin"
def rawQ : Nat := angleNat% "packed/p078/q.bin"
def rawB : Nat := angleNat% "packed/p078/b.bin"
def rawP : Nat := angleNat% "packed/p078/p.bin"
def rawMu : Nat := angleNat% "packed/p078/mu.bin"

def trial := piece 1631 38 1610 1614 14602967 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1608577858717147157860343162127739487373928511929561692449761055717635848225427950460690367745919668736,17541097629791723283081649504394687064009851107727765009675063587445301761968576521307864393164610850467569184,2766898181490513546178481944275811841866881012867418804807145600540957567000154035021986274452620504304729890927373568⟩
theorem actual : trial.Checks (limits.errors 703 1631) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P078

end MigrationWitness
