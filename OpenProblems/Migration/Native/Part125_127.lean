import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P127
def rawL : Nat := angleNat% "packed/p127/l.bin"
def rawR : Nat := angleNat% "packed/p127/r.bin"
def rawQ : Nat := angleNat% "packed/p127/q.bin"
def rawB : Nat := angleNat% "packed/p127/b.bin"
def rawP : Nat := angleNat% "packed/p127/p.bin"
def rawMu : Nat := angleNat% "packed/p127/mu.bin"

def trial := piece 1151 36 1119 1101 51093926 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨212078547798832929191388592843609412037774798427804016853780140307919480461915761638851989048467255983744,1101422724052858916529730133985484022288804112601246876530371216426567685596611632817507957021714263435353055616,9251587255315109332784673069869872500450364915696049569707360356453311939075095580162380806721287607023251207177311594496⟩
theorem actual : trial.Checks (limits.errors 703 1151) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P127

namespace P126
def rawL : Nat := angleNat% "packed/p126/l.bin"
def rawR : Nat := angleNat% "packed/p126/r.bin"
def rawQ : Nat := angleNat% "packed/p126/q.bin"
def rawB : Nat := angleNat% "packed/p126/b.bin"
def rawP : Nat := angleNat% "packed/p126/p.bin"
def rawMu : Nat := angleNat% "packed/p126/mu.bin"

def trial := piece 1175 36 1142 1119 49793859 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨122431524152971714041276651438352557778009216648218308195498960625805494739580052227858409128962436448256,661914437342476727330857852626408112405609741831423462345711357550486360694415661203226397491119579955307107456,7439536216207447335323707071910294078877854562949921476538330044900253094880126929494522707107809962512888532256488756736⟩
theorem actual : trial.Checks (limits.errors 703 1175) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P126

namespace P125
def rawL : Nat := angleNat% "packed/p125/l.bin"
def rawR : Nat := angleNat% "packed/p125/r.bin"
def rawQ : Nat := angleNat% "packed/p125/q.bin"
def rawB : Nat := angleNat% "packed/p125/b.bin"
def rawP : Nat := angleNat% "packed/p125/p.bin"
def rawMu : Nat := angleNat% "packed/p125/mu.bin"

def trial := piece 1191 36 1161 1142 48559106 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨180248429924550285240421383561970390753894120959523823275330307619132405563038357417534139367363174975360,1005133421036706277717829647310319876006135290615207895035253306883032828426249950624704999942194700721782700640,5592142494108862758202981980575178004882271704197710534531104604397120684140593105467580279034020529976113207502044963328⟩
theorem actual : trial.Checks (limits.errors 703 1191) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P125

end MigrationWitness
