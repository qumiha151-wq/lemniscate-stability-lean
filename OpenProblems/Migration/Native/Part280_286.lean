import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P286
def rawL : Nat := angleNat% "packed/p286/l.bin"
def rawR : Nat := angleNat% "packed/p286/r.bin"
def rawQ : Nat := angleNat% "packed/p286/q.bin"
def rawB : Nat := angleNat% "packed/p286/b.bin"
def rawP : Nat := angleNat% "packed/p286/p.bin"
def rawMu : Nat := angleNat% "packed/p286/mu.bin"

def trial := piece 431 24 422 420 729431055 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨31996743024047275719149799614107257296655919850060307278923976934173476299876582264180602513578466270594873217256448,24114265863817213270074514623284361220815508733576544568456995932332029808644661924334988655186015295919770367120938750656,817444330906230956384508351129344239258395102139684517727830955580363230159798065251781336318065304444020459911239470572375483442688⟩
theorem actual : trial.Checks (limits.errors 703 431) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P286

namespace P285
def rawL : Nat := angleNat% "packed/p285/l.bin"
def rawR : Nat := angleNat% "packed/p285/r.bin"
def rawQ : Nat := angleNat% "packed/p285/q.bin"
def rawB : Nat := angleNat% "packed/p285/b.bin"
def rawP : Nat := angleNat% "packed/p285/p.bin"
def rawMu : Nat := angleNat% "packed/p285/mu.bin"

def trial := piece 431 24 422 422 712484739 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨38477207825908671070716695064037098470271448082277086137393580919299784091414849586179901180060262048373182694264832,29063821520229523090148743526361446123176497961889373369642688719793511681937821004284680433623031703867838943171082059712,739971224981570073254570429297258721362657535286396945986948490873729957546598027663119768104959673586959454815175713400460589963776⟩
theorem actual : trial.Checks (limits.errors 703 431) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P285

namespace P284
def rawL : Nat := angleNat% "packed/p284/l.bin"
def rawR : Nat := angleNat% "packed/p284/r.bin"
def rawQ : Nat := angleNat% "packed/p284/q.bin"
def rawB : Nat := angleNat% "packed/p284/b.bin"
def rawP : Nat := angleNat% "packed/p284/p.bin"
def rawMu : Nat := angleNat% "packed/p284/mu.bin"

def trial := piece 439 26 426 422 696830493 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6582908207989062468461606267989903708209667956493301688209532663763992891307781667374628122339777203488128093800832,5114008288046186485664312090846975360997716702848989083635756797385327718567587955407885143983658641291054174384748835712,621854825036166978800568150377462036486299133959490129938740854635255972367215595370669029626896435986314348451761925489015151343616⟩
theorem actual : trial.Checks (limits.errors 703 439) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P284

namespace P283
def rawL : Nat := angleNat% "packed/p283/l.bin"
def rawR : Nat := angleNat% "packed/p283/r.bin"
def rawQ : Nat := angleNat% "packed/p283/q.bin"
def rawB : Nat := angleNat% "packed/p283/b.bin"
def rawP : Nat := angleNat% "packed/p283/p.bin"
def rawMu : Nat := angleNat% "packed/p283/mu.bin"

def trial := piece 439 26 426 426 682202520 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨7933530094180774321073735409607423005734340062106147210105462188672786600372870581273747619297838402344871665695744,6217501804398677325267078828679649733732650362393876417532385833367229328395525851090285676620456609626032209725857176352,394716599310343411309349495997847763226676735104381312175332568050308293307514370073941646044044638697380561256477598681998567686144⟩
theorem actual : trial.Checks (limits.errors 703 439) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P283

namespace P282
def rawL : Nat := angleNat% "packed/p282/l.bin"
def rawR : Nat := angleNat% "packed/p282/r.bin"
def rawQ : Nat := angleNat% "packed/p282/q.bin"
def rawB : Nat := angleNat% "packed/p282/b.bin"
def rawP : Nat := angleNat% "packed/p282/p.bin"
def rawMu : Nat := angleNat% "packed/p282/mu.bin"

def trial := piece 439 26 426 426 668463594 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8999076815488677092437660827004758724662219436605824501462738639078164084414580387961077729262236637193338623404032,7043820931614657330284688267621071145085958304337703024932823826229075234369048947880256373422024479120765836630740679808,435519730801086421410028696109570248748927378016670342529809177762908151055120746892311538650046997140219613621915255550188434385920⟩
theorem actual : trial.Checks (limits.errors 703 439) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P282

namespace P281
def rawL : Nat := angleNat% "packed/p281/l.bin"
def rawR : Nat := angleNat% "packed/p281/r.bin"
def rawQ : Nat := angleNat% "packed/p281/q.bin"
def rawB : Nat := angleNat% "packed/p281/b.bin"
def rawP : Nat := angleNat% "packed/p281/p.bin"
def rawMu : Nat := angleNat% "packed/p281/mu.bin"

def trial := piece 439 26 427 426 655740952 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨9430419014629828482842388344231090058367319419807838071990862884034199645742002655969038567434314409780470829427968,7423399918634873708611210818409194382683139586456449432749130707033385002771438325307101292176217716315318499909038240576,398638060638617422699707397225147955781092921201955085963339029614853614783138256571151469936870958259029326849242740550649799970816⟩
theorem actual : trial.Checks (limits.errors 703 439) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P281

namespace P280
def rawL : Nat := angleNat% "packed/p280/l.bin"
def rawR : Nat := angleNat% "packed/p280/r.bin"
def rawQ : Nat := angleNat% "packed/p280/q.bin"
def rawB : Nat := angleNat% "packed/p280/b.bin"
def rawP : Nat := angleNat% "packed/p280/p.bin"
def rawMu : Nat := angleNat% "packed/p280/mu.bin"

def trial := piece 439 26 430 427 643968118 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨9593051270990063539583961784217845463439938817017940438541000171227135492853892885436372249840415145943946225159424,7656905897617012287780307007176757657012236788508520866432608398870380057380117502030830537928830247488034345837564338880,267297631922039234947410237822917427204684692842843534679240903382815605301436300854619419647719292527408192879408595310370925850112⟩
theorem actual : trial.Checks (limits.errors 703 439) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P280

end MigrationWitness
