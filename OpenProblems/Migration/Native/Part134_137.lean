import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P137
def rawL : Nat := angleNat% "packed/p137/l.bin"
def rawR : Nat := angleNat% "packed/p137/r.bin"
def rawQ : Nat := angleNat% "packed/p137/q.bin"
def rawB : Nat := angleNat% "packed/p137/b.bin"
def rawP : Nat := angleNat% "packed/p137/p.bin"
def rawMu : Nat := angleNat% "packed/p137/mu.bin"

def trial := piece 1007 34 991 985 65261762 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2541780520653085957194596644862830953950657837647725290466992508943817806802896338239793641459765100944768,10432190440515381505155363432546842277709336377903803145115661669180173353460211453156111277058557695473448211200,18026380788675618417650230476134014344301394321405490593856315290683369024051483760513020911872583108363122044589186168832⟩
theorem actual : trial.Checks (limits.errors 703 1007) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P137

namespace P136
def rawL : Nat := angleNat% "packed/p136/l.bin"
def rawR : Nat := angleNat% "packed/p136/r.bin"
def rawQ : Nat := angleNat% "packed/p136/q.bin"
def rawB : Nat := angleNat% "packed/p136/b.bin"
def rawP : Nat := angleNat% "packed/p136/p.bin"
def rawMu : Nat := angleNat% "packed/p136/mu.bin"

def trial := piece 1015 34 998 991 63678911 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2226404297212401608462137728706974405330866300020997176499780538989252288250795588983854383605563647393664,9243024729241321023374350173292496469254110603670733935796048098773271387168901351733033813099358205106797059136,17703024602504971896762394075077564612643206771184511625751506197611751459783263490527467850549802172371835304375235041280⟩
theorem actual : trial.Checks (limits.errors 703 1015) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P136

namespace P135
def rawL : Nat := angleNat% "packed/p135/l.bin"
def rawR : Nat := angleNat% "packed/p135/r.bin"
def rawQ : Nat := angleNat% "packed/p135/q.bin"
def rawB : Nat := angleNat% "packed/p135/b.bin"
def rawP : Nat := angleNat% "packed/p135/p.bin"
def rawMu : Nat := angleNat% "packed/p135/mu.bin"

def trial := piece 1015 34 1005 998 62170722 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4914397173743138810069389804129237097636160831276437380535723419361290466881378854332854500585836023463040,20610796918595139630991005989255889233109189552615723533337351803309352215188620514054677181078128810654522380832,17301876790370116197671852806589635983370124677128177489035420301689453140749795863327917233531838808786801649786402209792⟩
theorem actual : trial.Checks (limits.errors 703 1015) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P135

namespace P134
def rawL : Nat := angleNat% "packed/p134/l.bin"
def rawR : Nat := angleNat% "packed/p134/r.bin"
def rawQ : Nat := angleNat% "packed/p134/q.bin"
def rawB : Nat := angleNat% "packed/p134/b.bin"
def rawP : Nat := angleNat% "packed/p134/p.bin"
def rawMu : Nat := angleNat% "packed/p134/mu.bin"

def trial := piece 1039 34 1015 1005 60663932 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨636858355595308419333049184767387732359440252713867650733958950349474822510140515153932672291275468016000,2743887678026628759097786530960298859406401598564744895622337403106083910863802397772564090305141984436234134592,14428479787500799350479646862068328257293304418005008628818806701797684837571348206709992723809320501816808045861428435968⟩
theorem actual : trial.Checks (limits.errors 703 1039) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P134

end MigrationWitness
