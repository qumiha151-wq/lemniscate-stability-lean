import Wire

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P416
def rawL : Nat := angleNat% "packed/p416/l.bin"
def rawR : Nat := angleNat% "packed/p416/r.bin"
def rawQ : Nat := angleNat% "packed/p416/q.bin"
def rawB : Nat := angleNat% "packed/p416/b.bin"
def rawP : Nat := angleNat% "packed/p416/p.bin"
def rawMu : Nat := angleNat% "packed/p416/mu.bin"

def trial := piece 207 22 199 200 8309043794 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨7499533293856031436193512254960838576578578279190321282009433194512115705230907504281961754670329023667312381424553061901312,1332454952900839050644165825557122878725335401231840758457322035078222735315742648423622139695089086521733836712963444417025943296,1405925539900068456692518088263840632953294987712919731649061550081014776725298647844834293681389896263597741617202242024098648540536112633856⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P416

namespace P415
def rawL : Nat := angleNat% "packed/p415/l.bin"
def rawR : Nat := angleNat% "packed/p415/r.bin"
def rawQ : Nat := angleNat% "packed/p415/q.bin"
def rawB : Nat := angleNat% "packed/p415/b.bin"
def rawP : Nat := angleNat% "packed/p415/p.bin"
def rawMu : Nat := angleNat% "packed/p415/mu.bin"

def trial := piece 207 22 199 199 8161267869 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨7259853840561497689551664771237550810933231766708942191447760472521850187049204664407328341854946648377009088795891539784704,1282040730476278027831723189901138878664372154354319238468806108265190945874187450794684759449627425103879319828807504418555801216,1751610861074642227592701888071757732039940739336324435013443623145191565210218466008750629301128308140243821224820187652559674935966619657216⟩
theorem actual : trial.Checks (limits.errors 703 207) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P415

namespace P414
def rawL : Nat := angleNat% "packed/p414/l.bin"
def rawR : Nat := angleNat% "packed/p414/r.bin"
def rawQ : Nat := angleNat% "packed/p414/q.bin"
def rawB : Nat := angleNat% "packed/p414/b.bin"
def rawP : Nat := angleNat% "packed/p414/p.bin"
def rawMu : Nat := angleNat% "packed/p414/mu.bin"

def trial := piece 215 22 203 199 8022190512 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨312229490002075346192027477411912362923158413025454767685565128424745641363370773718915068171344199810265379491380952958720,59935185302656763041633747123808296192185155853951974903033317726926059773728684471414124786009574362508519567124431277491518048,1090460721939874295020080351223273016285049853218673518727450455912091319443666684300045690192129004114633069253921787572922418693256502558720⟩
theorem actual : trial.Checks (limits.errors 703 215) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P414

namespace P413
def rawL : Nat := angleNat% "packed/p413/l.bin"
def rawR : Nat := angleNat% "packed/p413/r.bin"
def rawQ : Nat := angleNat% "packed/p413/q.bin"
def rawB : Nat := angleNat% "packed/p413/b.bin"
def rawP : Nat := angleNat% "packed/p413/p.bin"
def rawMu : Nat := angleNat% "packed/p413/mu.bin"

def trial := piece 215 22 203 203 7890616020 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨337292085403525703196801588295573793854301088746401875593259264366171262838463704721056403227202269772984564047964254459904,65118364752529032652442564594958677744690441476892121634223532688324474212742207851620095351183562535199581425914661960221334144,210263880308905538628669506798129978404063767316192169559481499289354761017160579027988701211379430210031218424063466852509320567264718336000⟩
theorem actual : trial.Checks (limits.errors 703 215) :=
  Band.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P413

end MigrationWitness
