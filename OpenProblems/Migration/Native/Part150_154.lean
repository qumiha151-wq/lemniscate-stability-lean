import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P154
def rawL : Nat := angleNat% "packed/p154/l.bin"
def rawR : Nat := angleNat% "packed/p154/r.bin"
def rawQ : Nat := angleNat% "packed/p154/q.bin"
def rawB : Nat := angleNat% "packed/p154/b.bin"
def rawP : Nat := angleNat% "packed/p154/p.bin"
def rawMu : Nat := angleNat% "packed/p154/mu.bin"

def trial := piece 887 32 865 861 90657827 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨16384051984280533696502670267635037699670944179128692861546691322040351194986723793594387766410336001943936,51547224105166255688620463223552105206271724717110490512394494150236796372316516182847493416240991375472799839072,319106441382388357966783099116848054009332807403607353561438356652263793804369676817064322849467290277580210596483613571584⟩
theorem actual : trial.Checks (limits.errors 703 887) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P154

namespace P153
def rawL : Nat := angleNat% "packed/p153/l.bin"
def rawR : Nat := angleNat% "packed/p153/r.bin"
def rawQ : Nat := angleNat% "packed/p153/q.bin"
def rawB : Nat := angleNat% "packed/p153/b.bin"
def rawP : Nat := angleNat% "packed/p153/p.bin"
def rawMu : Nat := angleNat% "packed/p153/mu.bin"

def trial := piece 895 32 877 865 89066056 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨11559797968577665261041540267584979889865634589004703795491298630120738955141550319100753616252375719307648,37168683558567063081079315218386325083424632283616407786007402369244554527950021598874364354900485896470805911104,241346647194151539309993795173581360081251168637552262653674726283911638618343404844777337360539304892326738732518212894720⟩
theorem actual : trial.Checks (limits.errors 703 895) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P153

namespace P152
def rawL : Nat := angleNat% "packed/p152/l.bin"
def rawR : Nat := angleNat% "packed/p152/r.bin"
def rawQ : Nat := angleNat% "packed/p152/q.bin"
def rawB : Nat := angleNat% "packed/p152/b.bin"
def rawP : Nat := angleNat% "packed/p152/p.bin"
def rawMu : Nat := angleNat% "packed/p152/mu.bin"

def trial := piece 895 32 881 877 87506604 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨24769151121871225741637952694147692003095644824819963275399197038000956784484801692327643651139848126648448,80325238114064482291137596453750039005557618637765337976524091690824257389900878059347975559971641945683161053216,164978839311769118961168838422032592908874075575377916484163797401836079733899506112306213781030061737942471990199252209664⟩
theorem actual : trial.Checks (limits.errors 703 895) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P152

namespace P151
def rawL : Nat := angleNat% "packed/p151/l.bin"
def rawR : Nat := angleNat% "packed/p151/r.bin"
def rawQ : Nat := angleNat% "packed/p151/q.bin"
def rawB : Nat := angleNat% "packed/p151/b.bin"
def rawP : Nat := angleNat% "packed/p151/p.bin"
def rawMu : Nat := angleNat% "packed/p151/mu.bin"

def trial := piece 903 32 884 881 85949976 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨19087635454754535071405670590328672834389291951126585209228036402225975653683262574899026879050351073068288,62418097745410754292804048604455542703224905228170791430349341374286682322632162695403370544751149973743928831744,228557101447985312091136880189205758769527167383271536623652138795164460622832232012767399432373719898143823714259222140928⟩
theorem actual : trial.Checks (limits.errors 703 903) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P151

namespace P150
def rawL : Nat := angleNat% "packed/p150/l.bin"
def rawR : Nat := angleNat% "packed/p150/r.bin"
def rawQ : Nat := angleNat% "packed/p150/q.bin"
def rawB : Nat := angleNat% "packed/p150/b.bin"
def rawP : Nat := angleNat% "packed/p150/p.bin"
def rawMu : Nat := angleNat% "packed/p150/mu.bin"

def trial := piece 911 32 890 884 84426263 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨14598917032917151768278720420196024178517366763461546123021179239972046789453490328185072779006118169197568,48471482982507356462469894807786602025333416941806571964623751565371673998605545201079975430986164356446754940352,260779882419400537065841816674980552041550165466595127414219882959602085478007227372774881514194291222905942780228820216576⟩
theorem actual : trial.Checks (limits.errors 703 911) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P150

end MigrationWitness
