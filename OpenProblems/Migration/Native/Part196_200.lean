import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P200
def rawL : Nat := angleNat% "packed/p200/l.bin"
def rawR : Nat := angleNat% "packed/p200/r.bin"
def rawQ : Nat := angleNat% "packed/p200/q.bin"
def rawB : Nat := angleNat% "packed/p200/b.bin"
def rawP : Nat := angleNat% "packed/p200/p.bin"
def rawMu : Nat := angleNat% "packed/p200/mu.bin"

def trial := piece 655 28 637 633 199727232 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨18121821503103763262558556255317212862108832978456754150924900891920270411301077762722638159169046469154943104,31331704120533486051100086915486416225331683521688841674107467253720504615326107798822771534946780347488966112660256,609550362674209223975009057173875737760161102453514552564544596750449642177886591616605444242121974274362755401285712813752320⟩
theorem actual : trial.Checks (limits.errors 703 655) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P200

namespace P199
def rawL : Nat := angleNat% "packed/p199/l.bin"
def rawR : Nat := angleNat% "packed/p199/r.bin"
def rawQ : Nat := angleNat% "packed/p199/q.bin"
def rawB : Nat := angleNat% "packed/p199/b.bin"
def rawP : Nat := angleNat% "packed/p199/p.bin"
def rawMu : Nat := angleNat% "packed/p199/mu.bin"

def trial := piece 655 28 643 637 196365259 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨32840467262549285939090644439408002233625685125531338922178496076294356300526080969029621933774317320294337536,57252213473009298105500615821808574840298245013367858249822644014459242514080095791424380253102266146112735662487936,461261907881616775613036412908281739724704684198999123512175284306616191729670914094292298045356746545357505770056617187491328⟩
theorem actual : trial.Checks (limits.errors 703 655) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P199

namespace P198
def rawL : Nat := angleNat% "packed/p198/l.bin"
def rawR : Nat := angleNat% "packed/p198/r.bin"
def rawQ : Nat := angleNat% "packed/p198/q.bin"
def rawB : Nat := angleNat% "packed/p198/b.bin"
def rawP : Nat := angleNat% "packed/p198/p.bin"
def rawMu : Nat := angleNat% "packed/p198/mu.bin"

def trial := piece 663 28 646 643 193113433 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨14473224254624939018130543386714746491155679866053824391025251585465509798127173634087839442768797952314112896,25777899167890094069672459805452480638777134102204462360407379625333218434978561017908196697174223177954218489570784,359666896982915492274410919796265354105239585244039328178972396630981190131457215037376314337319313620486620913463726841178112⟩
theorem actual : trial.Checks (limits.errors 703 663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P198

namespace P197
def rawL : Nat := angleNat% "packed/p197/l.bin"
def rawR : Nat := angleNat% "packed/p197/r.bin"
def rawQ : Nat := angleNat% "packed/p197/q.bin"
def rawB : Nat := angleNat% "packed/p197/b.bin"
def rawP : Nat := angleNat% "packed/p197/p.bin"
def rawMu : Nat := angleNat% "packed/p197/mu.bin"

def trial := piece 663 28 650 646 189923105 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨26373757678852765247405013193049553301017581424667035974285497541129854123913384101396327075839109381215486336,47071335817382309767405815255816112364800363874362105407233433911496090945822573697655039952408521010565800652742048,345051694467363102491830302345386698497397660012821241811517155714931711005109395573059962751289327629405895426926012658306048⟩
theorem actual : trial.Checks (limits.errors 703 663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P197

namespace P196
def rawL : Nat := angleNat% "packed/p196/l.bin"
def rawR : Nat := angleNat% "packed/p196/r.bin"
def rawQ : Nat := angleNat% "packed/p196/q.bin"
def rawB : Nat := angleNat% "packed/p196/b.bin"
def rawP : Nat := angleNat% "packed/p196/p.bin"
def rawMu : Nat := angleNat% "packed/p196/mu.bin"

def trial := piece 663 28 653 650 186742004 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨47655413705135637002836787479355024370559227024776174786210625215043774412154692981446135889421043853648341760,85419485479579328271142785036950271688520463140248281923943172333499448038722551842479337725084117136519286826886208,325283681916053806516828164828394354896776328249137766153566274231166701220503301182142752033011114218931027406874223650076672⟩
theorem actual : trial.Checks (limits.errors 703 663) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P196

end MigrationWitness
