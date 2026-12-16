import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P440
def rawL : Nat := angleNat% "packed/p440/l.bin"
def rawR : Nat := angleNat% "packed/p440/r.bin"
def rawQ : Nat := angleNat% "packed/p440/q.bin"
def rawB : Nat := angleNat% "packed/p440/b.bin"
def rawP : Nat := angleNat% "packed/p440/p.bin"
def rawMu : Nat := angleNat% "packed/p440/mu.bin"

def trial := piece 167 24 156 147 20540841197 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3899263278370991781786491071205583594631987445081306331881759209483630139426402082813543936225692599175536275790077789661952,490126429347309960374804469245939750192146702671453805242100821520172907366110976795630998306088539366686569148700953383132488096,306282819286213206227682523848018012269735088731404756423942087899752923548384217901294626910729578632262315320098034324218293101750537486524416⟩
theorem actual : trial.Checks (limits.errors 703 167) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P440

namespace P439
def rawL : Nat := angleNat% "packed/p439/l.bin"
def rawR : Nat := angleNat% "packed/p439/r.bin"
def rawQ : Nat := angleNat% "packed/p439/q.bin"
def rawB : Nat := angleNat% "packed/p439/b.bin"
def rawP : Nat := angleNat% "packed/p439/p.bin"
def rawMu : Nat := angleNat% "packed/p439/mu.bin"

def trial := piece 175 24 162 156 17131695091 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3871305312995653365112476947322616646190986225314644550825372584921322872357125247308373089191289601896903935341034579303424,438562765011837630717906419286514272312632332248579918349205359875259043713338518053413829608063989229231635986665286952495653472,18610156933747903815027605456632167539131423892114418646458752416135083767737983514682801236796960682939879404667671250588554495406141822247168⟩
theorem actual : trial.Checks (limits.errors 703 175) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P439

namespace P438
def rawL : Nat := angleNat% "packed/p438/l.bin"
def rawR : Nat := angleNat% "packed/p438/r.bin"
def rawQ : Nat := angleNat% "packed/p438/q.bin"
def rawB : Nat := angleNat% "packed/p438/b.bin"
def rawP : Nat := angleNat% "packed/p438/p.bin"
def rawMu : Nat := angleNat% "packed/p438/mu.bin"

def trial := piece 175 24 167 162 14876162073 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨64663961703292397056609336518065265699206938253064000512892087615923751982524509277393110560186861042944043133742526929017856,7721795011585158055237017718426942740468551916499324850939016678963783875449617377508520302805948548489368723375966030532482276992,24740045828150744917972869477844663171966889988884159424175089105071778805561042838703300054223033687495583661434551219023622971430775167162368⟩
theorem actual : trial.Checks (limits.errors 703 175) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P438

namespace P437
def rawL : Nat := angleNat% "packed/p437/l.bin"
def rawR : Nat := angleNat% "packed/p437/r.bin"
def rawQ : Nat := angleNat% "packed/p437/q.bin"
def rawB : Nat := angleNat% "packed/p437/b.bin"
def rawP : Nat := angleNat% "packed/p437/p.bin"
def rawMu : Nat := angleNat% "packed/p437/mu.bin"

def trial := piece 183 24 172 167 13313445818 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨17405109879669770528804985578856555894607902422811195339780641965669285752526044279959926614937316796470590548124883466130688,2225711879815989237821760904370270889103257398279352554352101210841428852936517123170826944639671313847104414700495003351016832480,24690565796509496194080510242020074366266850169541867232432092339766500529128789103852313897779681279783308239277165312181997233677926561166336⟩
theorem actual : trial.Checks (limits.errors 703 183) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P437

end MigrationWitness
