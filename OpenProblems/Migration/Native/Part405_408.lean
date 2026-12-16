import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P408
def rawL : Nat := angleNat% "packed/p408/l.bin"
def rawR : Nat := angleNat% "packed/p408/r.bin"
def rawQ : Nat := angleNat% "packed/p408/q.bin"
def rawB : Nat := angleNat% "packed/p408/b.bin"
def rawP : Nat := angleNat% "packed/p408/p.bin"
def rawMu : Nat := angleNat% "packed/p408/mu.bin"

def trial := piece 215 20 207 207 7317017178 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2326545401698956810417344083070667762453629476840004714039536863508961160943807269174380267224242563241061811375008566047744,434926505215463938304591724718439999944819148912325078855987500209726141584548168528640650321792706726902512822153516735230856896,296540976313041816594542513170813222362620837754430467389086487827708021809583089844417072288256681416847142607312540083007885763670807386112⟩
theorem actual : trial.Checks (limits.errors 703 215) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P408

namespace P407
def rawL : Nat := angleNat% "packed/p407/l.bin"
def rawR : Nat := angleNat% "packed/p407/r.bin"
def rawQ : Nat := angleNat% "packed/p407/q.bin"
def rawB : Nat := angleNat% "packed/p407/b.bin"
def rawP : Nat := angleNat% "packed/p407/p.bin"
def rawMu : Nat := angleNat% "packed/p407/mu.bin"

def trial := piece 215 20 209 207 7215658267 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3125889034426731489899653794757830802525664607918625082888544253713255672975431224527404195293090516539441328964218399424256,586639314542939490746563470545259892098578945805580484476040366894774973212326367402598195365802877776412116504648253354977797536,305116343830450067850479528487688708755281447726948593945168706716694172560308056843811115515514265876276899224729074002052997116926562930688⟩
theorem actual : trial.Checks (limits.errors 703 215) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P407

namespace P406
def rawL : Nat := angleNat% "packed/p406/l.bin"
def rawR : Nat := angleNat% "packed/p406/r.bin"
def rawQ : Nat := angleNat% "packed/p406/q.bin"
def rawB : Nat := angleNat% "packed/p406/b.bin"
def rawP : Nat := angleNat% "packed/p406/p.bin"
def rawMu : Nat := angleNat% "packed/p406/mu.bin"

def trial := piece 223 20 211 209 7118264299 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨204794033652048330605092270191107939069414142382138533551388386360443046271004075795462528383288710572660052202314115449088,40713903141359811337913065108372854113382927373548501330370565411325843349965064307904789035283993931399470596454951317030434432,204590106235075146109246501864422555830000333647110056356389632619376667473285148439957576150122418904416105540642100031236487847022544336128⟩
theorem actual : trial.Checks (limits.errors 703 223) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P406

namespace P405
def rawL : Nat := angleNat% "packed/p405/l.bin"
def rawR : Nat := angleNat% "packed/p405/r.bin"
def rawQ : Nat := angleNat% "packed/p405/q.bin"
def rawB : Nat := angleNat% "packed/p405/b.bin"
def rawP : Nat := angleNat% "packed/p405/p.bin"
def rawMu : Nat := angleNat% "packed/p405/mu.bin"

def trial := piece 223 20 212 211 7024033850 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨255209462220170208901507665939378695365910384485910302102388447912043824149221002155088817536037690438976170551618936304640,50155585043584879931623957995796476247431731934188600523744690444681992739704270161335601778617180605766270283268002133233735232,139707415524141180920905505621228204246025266253555252342852951808545603263444979991216091302940161879608893757927161844809227981269111614464⟩
theorem actual : trial.Checks (limits.errors 703 223) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P405

end MigrationWitness
