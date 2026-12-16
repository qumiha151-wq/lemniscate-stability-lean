import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P316
def rawL : Nat := angleNat% "packed/p316/l.bin"
def rawR : Nat := angleNat% "packed/p316/r.bin"
def rawQ : Nat := angleNat% "packed/p316/q.bin"
def rawB : Nat := angleNat% "packed/p316/b.bin"
def rawP : Nat := angleNat% "packed/p316/p.bin"
def rawMu : Nat := angleNat% "packed/p316/mu.bin"

def trial := piece 351 24 335 334 1539162169 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨280208673056731043622162917309579944987709943581347331741139214749848058632776634584031083939227231590157305367993088,133641479136455828963664456374803024576357160636816444170513779053992538227100595727037196016130624079487225664552181847392,137836248941742850711794405594586043988602609068629810531318768798569145964887262910178518262610530365031878206404837456643268556257280⟩
theorem actual : trial.Checks (limits.errors 703 351) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P316

namespace P315
def rawL : Nat := angleNat% "packed/p315/l.bin"
def rawR : Nat := angleNat% "packed/p315/r.bin"
def rawQ : Nat := angleNat% "packed/p315/q.bin"
def rawB : Nat := angleNat% "packed/p315/b.bin"
def rawP : Nat := angleNat% "packed/p315/p.bin"
def rawMu : Nat := angleNat% "packed/p315/mu.bin"

def trial := piece 351 24 337 335 1502437269 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨443747629855919570700972866204698100144594747901981308361700506578856942131875097384362116327619632132688251573037696,215071477739153307661190229851529608058654330307801936107089791811997822997741545746167285964383812139775221931886075668448,91829259743829952017384997427138771578486736538453024599337883211779204637928156475966415140040717640657237000144658760789694199707392⟩
theorem actual : trial.Checks (limits.errors 703 351) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P315

namespace P314
def rawL : Nat := angleNat% "packed/p314/l.bin"
def rawR : Nat := angleNat% "packed/p314/r.bin"
def rawQ : Nat := angleNat% "packed/p314/q.bin"
def rawB : Nat := angleNat% "packed/p314/b.bin"
def rawP : Nat := angleNat% "packed/p314/p.bin"
def rawMu : Nat := angleNat% "packed/p314/mu.bin"

def trial := piece 351 24 341 337 1466600514 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨734278294712478635740845790456892127896044323627055550359222021030598852626058914440024917858700036336916465263369088,362923923955592559939434108925061214023241208576117038955741606170047516043852417897883413825935943447729959922872826149760,72090342064250248841852409808912918630993405801432791611654153500016343582768243944928369487857821199095443568059343148672935191162880⟩
theorem actual : trial.Checks (limits.errors 703 351) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P314

namespace P313
def rawL : Nat := angleNat% "packed/p313/l.bin"
def rawR : Nat := angleNat% "packed/p313/r.bin"
def rawQ : Nat := angleNat% "packed/p313/q.bin"
def rawB : Nat := angleNat% "packed/p313/b.bin"
def rawP : Nat := angleNat% "packed/p313/p.bin"
def rawMu : Nat := angleNat% "packed/p313/mu.bin"

def trial := piece 359 24 343 341 1432024769 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨141198458655482170028944135048121451771179737075473088295074093494254060850457217682360894506027794157894685203458944,71318362704986772341264084041670896681458975603013073349544285207294979592772210059424846795910337677080834847667362254528,56381248408827157511831556131841882582025575930855533882804099929574629364576423078425661847356766823627709773309910091609535103288576⟩
theorem actual : trial.Checks (limits.errors 703 359) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P313

namespace P312
def rawL : Nat := angleNat% "packed/p312/l.bin"
def rawR : Nat := angleNat% "packed/p312/r.bin"
def rawQ : Nat := angleNat% "packed/p312/q.bin"
def rawB : Nat := angleNat% "packed/p312/b.bin"
def rawP : Nat := angleNat% "packed/p312/p.bin"
def rawMu : Nat := angleNat% "packed/p312/mu.bin"

def trial := piece 359 24 345 343 1398678988 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨265753599309236151548243775908682422623393429229739530695335730602334785889119097844528811901013743932158181619963392,134562084849040768747977050842026281366124673481808697263843739288071875405789372052909318709864972762877610827250201672192,54151574220825856536903250763158647566463024168994188313634510976693789335773692984646001379796065169350280839434993625652115260149760⟩
theorem actual : trial.Checks (limits.errors 703 359) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P312

namespace P311
def rawL : Nat := angleNat% "packed/p311/l.bin"
def rawR : Nat := angleNat% "packed/p311/r.bin"
def rawQ : Nat := angleNat% "packed/p311/q.bin"
def rawB : Nat := angleNat% "packed/p311/b.bin"
def rawP : Nat := angleNat% "packed/p311/p.bin"
def rawMu : Nat := angleNat% "packed/p311/mu.bin"

def trial := piece 359 24 349 345 1366323854 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨533161378745964898759316988090721112122997052594288477851298007167289834761597838408717827815107244585255827069756416,274620313759475753582682849130040202795441233544699482856582762509304518608166813011678424276203800525374932246032820433408,69668418516222710027456130627755612505545360572400195590624608636669370396780935415313759076143892284103015329145611002487288052723200⟩
theorem actual : trial.Checks (limits.errors 703 359) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P311

namespace P310
def rawL : Nat := angleNat% "packed/p310/l.bin"
def rawR : Nat := angleNat% "packed/p310/r.bin"
def rawQ : Nat := angleNat% "packed/p310/q.bin"
def rawB : Nat := angleNat% "packed/p310/b.bin"
def rawP : Nat := angleNat% "packed/p310/p.bin"
def rawMu : Nat := angleNat% "packed/p310/mu.bin"

def trial := piece 367 24 353 349 1334844909 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨137452872873504427880111381732752216786796619774260735157610893483827429256170745047613096129772827683018856868644352,72977772990897772173618112602045694314635050534379191420787347472836249411560344132218353517131672627534756534078031132416,26310092759051263806595452131516067433612747243104426628628209465925491699806416965060317598718531604829138794849572483962058670206464⟩
theorem actual : trial.Checks (limits.errors 703 367) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P310

namespace P309
def rawL : Nat := angleNat% "packed/p309/l.bin"
def rawR : Nat := angleNat% "packed/p309/r.bin"
def rawQ : Nat := angleNat% "packed/p309/q.bin"
def rawB : Nat := angleNat% "packed/p309/b.bin"
def rawP : Nat := angleNat% "packed/p309/p.bin"
def rawMu : Nat := angleNat% "packed/p309/mu.bin"

def trial := piece 367 24 357 353 1304538678 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨304046579456736970622267776083875236150735211904380193344724410243087831893124634487044968859232419615611949683720320,163027344453134392043608498814436375616699825239004949501519829647238054777997786956152940898984095601624269209056491644192,21422782958931510302453123494718635504809347080838298410211147222280285240229569416147901130484213388951157698437243549254948882452480⟩
theorem actual : trial.Checks (limits.errors 703 367) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P309

namespace P308
def rawL : Nat := angleNat% "packed/p308/l.bin"
def rawR : Nat := angleNat% "packed/p308/r.bin"
def rawQ : Nat := angleNat% "packed/p308/q.bin"
def rawB : Nat := angleNat% "packed/p308/b.bin"
def rawP : Nat := angleNat% "packed/p308/p.bin"
def rawMu : Nat := angleNat% "packed/p308/mu.bin"

def trial := piece 367 24 358 357 1275373899 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨695651176670718056333046502004262213524224273224729566616977560846412526769516906077925120617713843760802441661037312,373304414756317984012826185392414244509748408195219158640575310451170490926715481492300619003912777087466912344457799990912,26645766313538462173515611880603307863231159757172075387980837197242066231330768672078455963326571349786554295332487298443807027560192⟩
theorem actual : trial.Checks (limits.errors 703 367) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P308

namespace P307
def rawL : Nat := angleNat% "packed/p307/l.bin"
def rawR : Nat := angleNat% "packed/p307/r.bin"
def rawQ : Nat := angleNat% "packed/p307/q.bin"
def rawB : Nat := angleNat% "packed/p307/b.bin"
def rawP : Nat := angleNat% "packed/p307/p.bin"
def rawMu : Nat := angleNat% "packed/p307/mu.bin"

def trial := piece 375 24 361 358 1246932816 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨189365115143121761872260205109078888683396581969699692667847531464602158390600484842819425775407680350724336912021888,104926268308588330525063673879497767090339326205589030592535668974517054338129304742726734761286951197384830326415520252544,34990343349111663651119183904690171153794899276748143185305315944921089154026653037944875219607599734666322492656785234747026265083904⟩
theorem actual : trial.Checks (limits.errors 703 375) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P307

namespace P306
def rawL : Nat := angleNat% "packed/p306/l.bin"
def rawR : Nat := angleNat% "packed/p306/r.bin"
def rawQ : Nat := angleNat% "packed/p306/q.bin"
def rawB : Nat := angleNat% "packed/p306/b.bin"
def rawP : Nat := angleNat% "packed/p306/p.bin"
def rawMu : Nat := angleNat% "packed/p306/mu.bin"

def trial := piece 383 24 368 361 1219510548 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨50779402668916396669272281596866940932932096495566516383178114056512627230011037327830806093507559554570548404500224,29307636002261677042270599863554544080830124627344025402317841615281794544512375969879961701003094211942465295117583747872,22993983515809958527960875915947738720260447549213702870647570670847435125238851166448827325578874070486593962329590943796425155112960⟩
theorem actual : trial.Checks (limits.errors 703 383) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P306

end MigrationWitness
