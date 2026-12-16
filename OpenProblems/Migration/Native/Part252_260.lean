import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P260
def rawL : Nat := angleNat% "packed/p260/l.bin"
def rawR : Nat := angleNat% "packed/p260/r.bin"
def rawQ : Nat := angleNat% "packed/p260/q.bin"
def rawB : Nat := angleNat% "packed/p260/b.bin"
def rawP : Nat := angleNat% "packed/p260/p.bin"
def rawMu : Nat := angleNat% "packed/p260/mu.bin"

def trial := piece 487 26 472 468 507017583 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨183979549300475275317138145558511967108138915525949587359397191473259271478866066829765365048933966881564874662016,178561867323500819972822014762302271770885458670221521931783947514528684058906191950351325964771102352608033139627534368,12614004795711378676195589692409804218673575401307633887064633023056633318675694374511648970698559775207616601520724093383397998080⟩
theorem actual : trial.Checks (limits.errors 703 487) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P260

namespace P259
def rawL : Nat := angleNat% "packed/p259/l.bin"
def rawR : Nat := angleNat% "packed/p259/r.bin"
def rawQ : Nat := angleNat% "packed/p259/q.bin"
def rawB : Nat := angleNat% "packed/p259/b.bin"
def rawP : Nat := angleNat% "packed/p259/p.bin"
def rawMu : Nat := angleNat% "packed/p259/mu.bin"

def trial := piece 487 26 475 472 502182672 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨268699954285372325651221566135239629886673772966733536357377823447731181590929081129590344456454942541183531347328,261463745018901191453658784644590872941939718355222838111574336596042624251707660864519922188817210638490057336945378368,7822506985276987138407774456964093632889361623015955886681484694390351012428247517136311570683544537300875677976612879386151104512⟩
theorem actual : trial.Checks (limits.errors 703 487) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P259

namespace P258
def rawL : Nat := angleNat% "packed/p258/l.bin"
def rawR : Nat := angleNat% "packed/p258/r.bin"
def rawQ : Nat := angleNat% "packed/p258/q.bin"
def rawB : Nat := angleNat% "packed/p258/b.bin"
def rawP : Nat := angleNat% "packed/p258/p.bin"
def rawMu : Nat := angleNat% "packed/p258/mu.bin"

def trial := piece 487 26 474 475 497448729 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨372874093895134606841091981986754792497330090626438636291209705708016460923817594231314923320464577828238739951616,360083667777346900387721762057401200702023718695822180004796184858049659417627519127027764061258341948804764621294103136,9168541778567667549757054767108341175465053226901642268781509048918893894577764761978989684419049695239576523059923458105249222912⟩
theorem actual : trial.Checks (limits.errors 703 487) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P258

namespace P257
def rawL : Nat := angleNat% "packed/p257/l.bin"
def rawR : Nat := angleNat% "packed/p257/r.bin"
def rawQ : Nat := angleNat% "packed/p257/q.bin"
def rawB : Nat := angleNat% "packed/p257/b.bin"
def rawP : Nat := angleNat% "packed/p257/p.bin"
def rawMu : Nat := angleNat% "packed/p257/mu.bin"

def trial := piece 487 26 480 474 492613580 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨500501488351236580340489795467427584441648174993035875530322168939554979703298577549203379778041292840059632985600,489166236300220907784649448145668441702912410652102045249587773404406495085171352767009805688805497528446205616878238944,7736645266786041629910460452201140062855112567178828003932920512806282801820008215861883478581129662083908108396468531664163331072⟩
theorem actual : trial.Checks (limits.errors 703 487) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P257

namespace P256
def rawL : Nat := angleNat% "packed/p256/l.bin"
def rawR : Nat := angleNat% "packed/p256/r.bin"
def rawQ : Nat := angleNat% "packed/p256/q.bin"
def rawB : Nat := angleNat% "packed/p256/b.bin"
def rawP : Nat := angleNat% "packed/p256/p.bin"
def rawMu : Nat := angleNat% "packed/p256/mu.bin"

def trial := piece 495 26 481 480 487732527 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨121124836527658652838120424647333761821527888510095747016051670502301922041688911846982294713112649903794021458560,121476091371300801125117829459589064471849854431732407176905233744291158847191158059933901934733860516621162069508537504,4159003698995699234373552098513581925652373982737474912205891724875768656308775302461932982311788278081746773230675152019767268096⟩
theorem actual : trial.Checks (limits.errors 703 495) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P256

namespace P255
def rawL : Nat := angleNat% "packed/p255/l.bin"
def rawR : Nat := angleNat% "packed/p255/r.bin"
def rawQ : Nat := angleNat% "packed/p255/q.bin"
def rawB : Nat := angleNat% "packed/p255/b.bin"
def rawP : Nat := angleNat% "packed/p255/p.bin"
def rawMu : Nat := angleNat% "packed/p255/mu.bin"

def trial := piece 495 26 482 481 482858303 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨163725013567607815018013214885246534506146296494420606451767551982646267615308148723262410709720663854534696028288,164435560285836877345474099412691027894964797672224401397297497247071644221998714338860395386894979257493436403435905504,4613135131472070383676470035058657254508440936599709460023892582710292507550753135744106723469513293753950571137565575661035559680⟩
theorem actual : trial.Checks (limits.errors 703 495) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P255

namespace P254
def rawL : Nat := angleNat% "packed/p254/l.bin"
def rawR : Nat := angleNat% "packed/p254/r.bin"
def rawQ : Nat := angleNat% "packed/p254/q.bin"
def rawB : Nat := angleNat% "packed/p254/b.bin"
def rawP : Nat := angleNat% "packed/p254/p.bin"
def rawMu : Nat := angleNat% "packed/p254/mu.bin"

def trial := piece 495 26 484 482 477798735 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨209761957509883994082030908637994915200749191436119487668457469325647946281682598360599545897488805399650108559744,210651039433902274895319854827150359977758572597264355943409630202506517693945276319689328275975035142051781346289006176,4292363593621727422895696959241732678376389025354539254620979107772913330152644232891138245017779895456546960354222935513222650112⟩
theorem actual : trial.Checks (limits.errors 703 495) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P254

namespace P253
def rawL : Nat := angleNat% "packed/p253/l.bin"
def rawR : Nat := angleNat% "packed/p253/r.bin"
def rawQ : Nat := angleNat% "packed/p253/q.bin"
def rawB : Nat := angleNat% "packed/p253/b.bin"
def rawP : Nat := angleNat% "packed/p253/p.bin"
def rawMu : Nat := angleNat% "packed/p253/mu.bin"

def trial := piece 503 26 487 484 472786310 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨46224870087736591927133680244175801360301778609835336467620487785688894671697857510164028499155134190645301474688,47541004667931449116195163924838631940791263506751229169274222262115390466923337950446771290408780605284205928237355200,3195520052269476210570759591192438202156041521434879474388177955383701876577527088929365501424532097555385529129875501097710684160⟩
theorem actual : trial.Checks (limits.errors 703 503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P253

namespace P252
def rawL : Nat := angleNat% "packed/p252/l.bin"
def rawR : Nat := angleNat% "packed/p252/r.bin"
def rawQ : Nat := angleNat% "packed/p252/q.bin"
def rawB : Nat := angleNat% "packed/p252/b.bin"
def rawP : Nat := angleNat% "packed/p252/p.bin"
def rawMu : Nat := angleNat% "packed/p252/mu.bin"

def trial := piece 503 26 488 487 467572698 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨57421664992236891489046587546698461754290675204193508113596711454202974706986675439926613648372162447489748969344,59742850420614163928589633433954541359023243589678525473885675567095283223590321985669121100112264880077965178092985696,2636426680387875958999220636875750914225736438948538534549344813216305992302263479812593125336399368798219047139753472649607230976⟩
theorem actual : trial.Checks (limits.errors 703 503) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P252

end MigrationWitness
