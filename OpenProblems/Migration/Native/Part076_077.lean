import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P077
def rawL : Nat := angleNat% "packed/p077/l.bin"
def rawR : Nat := angleNat% "packed/p077/r.bin"
def rawQ : Nat := angleNat% "packed/p077/q.bin"
def rawB : Nat := angleNat% "packed/p077/b.bin"
def rawP : Nat := angleNat% "packed/p077/p.bin"
def rawMu : Nat := angleNat% "packed/p077/mu.bin"

def trial := piece 1639 38 1615 1610 14164716 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨610952733494443568906240385179624149718738940525250651344085699962766865729068692611848529439389807232,6738876421664146974899455131103214290750089646570783771412964350164544426616945486218342762741416920059834432,2011443582623261677558583990441425357951756781238519740825116914108365704740050970096304362209696544075517419130511360⟩
theorem actual : trial.Checks (limits.errors 703 1639) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P077

namespace P076
def rawL : Nat := angleNat% "packed/p076/l.bin"
def rawR : Nat := angleNat% "packed/p076/r.bin"
def rawQ : Nat := angleNat% "packed/p076/q.bin"
def rawB : Nat := angleNat% "packed/p076/b.bin"
def rawP : Nat := angleNat% "packed/p076/p.bin"
def rawMu : Nat := angleNat% "packed/p076/mu.bin"

def trial := piece 1639 38 1615 1615 13737091 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨535257471688301443102860411422412747645346793425259002984989310755974653365858171735629748423978739200,5877624459547435947360033882625728489449565421909668706683924055625594063756030173232821735010448136837216800,1301789761689480018914979600563996470644820726353617507064568360085624353633026335265659418378665595672697030969022208⟩
theorem actual : trial.Checks (limits.errors 703 1639) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P076

end MigrationWitness
