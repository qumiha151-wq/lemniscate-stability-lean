import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P113
def rawL : Nat := angleNat% "packed/p113/l.bin"
def rawR : Nat := angleNat% "packed/p113/r.bin"
def rawQ : Nat := angleNat% "packed/p113/q.bin"
def rawB : Nat := angleNat% "packed/p113/b.bin"
def rawP : Nat := angleNat% "packed/p113/p.bin"
def rawMu : Nat := angleNat% "packed/p113/mu.bin"

def trial := piece 1383 38 1361 1354 25317582 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨134842500281151351010987394598706243320674206189130077195760202611175360614261907998169985604417204961664,1024152927115395828546105710368590040440713614034176876135182345633122206084506741334818502956131552201462322240,884448091174369828743630568078802361503787190380374847041679731134754949930117010824507386521354911346683818517165931008⟩
theorem actual : trial.Checks (limits.errors 703 1383) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P113

namespace P112
def rawL : Nat := angleNat% "packed/p112/l.bin"
def rawR : Nat := angleNat% "packed/p112/r.bin"
def rawQ : Nat := angleNat% "packed/p112/q.bin"
def rawB : Nat := angleNat% "packed/p112/b.bin"
def rawP : Nat := angleNat% "packed/p112/p.bin"
def rawMu : Nat := angleNat% "packed/p112/mu.bin"

def trial := piece 1391 38 1365 1361 24355840 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨102303640337074105402093153128393804678204437974185508533352116839016210084355179340044661031685146441856,784141035618179730225596124201791585098892337401576800704036790679732484806271230719364430014850188449235317664,880322285974016498220588128006103525113727979175610029367612223895152850274953173759045328554158883802279405979611168768⟩
theorem actual : trial.Checks (limits.errors 703 1391) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P112

end MigrationWitness
