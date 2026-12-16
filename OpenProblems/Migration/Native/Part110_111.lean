import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P111
def rawL : Nat := angleNat% "packed/p111/l.bin"
def rawR : Nat := angleNat% "packed/p111/r.bin"
def rawQ : Nat := angleNat% "packed/p111/q.bin"
def rawB : Nat := angleNat% "packed/p111/b.bin"
def rawP : Nat := angleNat% "packed/p111/p.bin"
def rawMu : Nat := angleNat% "packed/p111/mu.bin"

def trial := piece 1399 38 1374 1365 23564104 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨63988712671270411367204938428490689490860636003900480056024026690591600049569996911770943593012288304000,503126417037301539122545708275025338800192500234061577356593455821746043543568401690407128275193605972064718112,672592334058583674437537930045773397867640578665891087959156352427023019245128023102951103024171648997626298333759488000⟩
theorem actual : trial.Checks (limits.errors 703 1399) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P111

namespace P110
def rawL : Nat := angleNat% "packed/p110/l.bin"
def rawR : Nat := angleNat% "packed/p110/r.bin"
def rawQ : Nat := angleNat% "packed/p110/q.bin"
def rawB : Nat := angleNat% "packed/p110/b.bin"
def rawP : Nat := angleNat% "packed/p110/p.bin"
def rawMu : Nat := angleNat% "packed/p110/mu.bin"

def trial := piece 1391 38 1374 1374 22911677 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨157646372073433736364373589937610477998379390124850097440925953787803763378137660631340755616896178509440,1242800402434354581890570347471839454809289276845738974426076463814475701929700600640455949206696961388770307776,421892146165367411138908482146321929992663860286056075642270984144998800164146620244859869719736777358356379262140188416⟩
theorem actual : trial.Checks (limits.errors 703 1391) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P110

end MigrationWitness
