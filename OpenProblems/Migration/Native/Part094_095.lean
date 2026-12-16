import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P095
def rawL : Nat := angleNat% "packed/p095/l.bin"
def rawR : Nat := angleNat% "packed/p095/r.bin"
def rawQ : Nat := angleNat% "packed/p095/q.bin"
def rawB : Nat := angleNat% "packed/p095/b.bin"
def rawP : Nat := angleNat% "packed/p095/p.bin"
def rawMu : Nat := angleNat% "packed/p095/mu.bin"

def trial := piece 1615 36 1585 1569 16797624 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5196899352072548996514035364913249771578409546768890417241156082348363803231486193208454734215478986112,53186285020188113443120439459242735110679474677103252737674324527372010928808871919554508651825971228648714496,44647393106397291971793025459757858200017496719745860438756896501261432152113595138913939696889485367310458308840830976⟩
theorem actual : trial.Checks (limits.errors 703 1615) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P095

namespace P094
def rawL : Nat := angleNat% "packed/p094/l.bin"
def rawR : Nat := angleNat% "packed/p094/r.bin"
def rawQ : Nat := angleNat% "packed/p094/q.bin"
def rawB : Nat := angleNat% "packed/p094/b.bin"
def rawP : Nat := angleNat% "packed/p094/p.bin"
def rawMu : Nat := angleNat% "packed/p094/mu.bin"

def trial := piece 1631 36 1598 1585 16290541 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4298228837028306269311905785198183694506967465160782500529140910181460670964147601812394670340113054976,44801643246581763691579835862395528006320627702077967294770011295788078740721326087692895443479833173649081920,45232722796129585426161623717907456707499811488354768682050270707939972758501081980643907292350619438500001219774055168⟩
theorem actual : trial.Checks (limits.errors 703 1631) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P094

end MigrationWitness
