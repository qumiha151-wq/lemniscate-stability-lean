import Wire
import Migration.CompactTestFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P329
def rawL : Nat := angleNat% "packed/p329/l.bin"
def rawR : Nat := angleNat% "packed/p329/r.bin"
def rawQ : Nat := angleNat% "packed/p329/q.bin"
def rawB : Nat := angleNat% "packed/p329/b.bin"
def rawP : Nat := angleNat% "packed/p329/p.bin"
def rawMu : Nat := angleNat% "packed/p329/mu.bin"

def trial := piece 319 24 309 305 2133176494 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5814183179613060539136846681170193380634769272328635721067977964732972441967284227753148115644023572466208089928856192,2344963153535416722899539217488245393882617904765969727065349469993741779712008306507160851887068125873840546655128735585344,1046375725143746106019585693098863222663866220699137156962093918105548929858040858172110251605704112179757042954510259348036226277170688⟩
theorem actual : trial.Checks (limits.errors 703 319) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P329

namespace P328
def rawL : Nat := angleNat% "packed/p328/l.bin"
def rawR : Nat := angleNat% "packed/p328/r.bin"
def rawQ : Nat := angleNat% "packed/p328/q.bin"
def rawB : Nat := angleNat% "packed/p328/b.bin"
def rawP : Nat := angleNat% "packed/p328/p.bin"
def rawMu : Nat := angleNat% "packed/p328/mu.bin"

def trial := piece 319 24 311 309 2079177329 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨9324128934231758873455306554686847001928863355343704567790425143121629013427395058008706308257283834020013131591491968,3796068110319039109173425641618833958331680998191710559000597547005572067089432945863955751979286001044968698166469085829216,595966545009898107214397036094111020846519265476031805814807457230183997173660477154544329784361869705087015930117612796335566491392256⟩
theorem actual : trial.Checks (limits.errors 703 319) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P328

namespace P327
def rawL : Nat := angleNat% "packed/p327/l.bin"
def rawR : Nat := angleNat% "packed/p327/r.bin"
def rawQ : Nat := angleNat% "packed/p327/q.bin"
def rawB : Nat := angleNat% "packed/p327/b.bin"
def rawP : Nat := angleNat% "packed/p327/p.bin"
def rawMu : Nat := angleNat% "packed/p327/mu.bin"

def trial := piece 327 24 312 311 2026480336 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1331328115540053483528900987186528559998514656634229911429054079304793265808390633013769949838038743091758679428318208,554870535603113660224198694781976043777546281131798592218346271457798502754806863808276107006586951111528647839064844603232,539928466207768590835111543404220328708272225871512311715763920804554989129709756185719073082982308990846293370889704592296326978084864⟩
theorem actual : trial.Checks (limits.errors 703 327) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P327

namespace P326
def rawL : Nat := angleNat% "packed/p326/l.bin"
def rawR : Nat := angleNat% "packed/p326/r.bin"
def rawQ : Nat := angleNat% "packed/p326/q.bin"
def rawB : Nat := angleNat% "packed/p326/b.bin"
def rawP : Nat := angleNat% "packed/p326/p.bin"
def rawMu : Nat := angleNat% "packed/p326/mu.bin"

def trial := piece 327 24 314 312 1975387752 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2174251037232150018384225604837519435935932889398307475174802423730163792567662787738534789910018880862176044046272768,914225861280995778298916004325769144759162435999623540580898685481349055111902811142046143869756714025702989214616569293792,555385077187961003572284833023682340559230165635276097882423832514366884980976697645957246156602762109636032916205190215234521587998720⟩
theorem actual : trial.Checks (limits.errors 703 327) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P326

namespace P325
def rawL : Nat := angleNat% "packed/p325/l.bin"
def rawR : Nat := angleNat% "packed/p325/r.bin"
def rawQ : Nat := angleNat% "packed/p325/q.bin"
def rawB : Nat := angleNat% "packed/p325/b.bin"
def rawP : Nat := angleNat% "packed/p325/p.bin"
def rawMu : Nat := angleNat% "packed/p325/mu.bin"

def trial := piece 327 24 317 314 1925902742 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3530875714882446675228290068055468234829174504593861566260699040898165744893609588308627483198069427522743507571499520,1504572842939237796846128685290708684055290494606684247628601714332833352027543183754504758768116912553369402635239243993888,434703551668729823554244341942278020050319384849482131402662525841609095829542609438412804757975662817383690857436103379777324514672128⟩
theorem actual : trial.Checks (limits.errors 703 327) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P325

namespace P324
def rawL : Nat := angleNat% "packed/p324/l.bin"
def rawR : Nat := angleNat% "packed/p324/r.bin"
def rawQ : Nat := angleNat% "packed/p324/q.bin"
def rawB : Nat := angleNat% "packed/p324/b.bin"
def rawP : Nat := angleNat% "packed/p324/p.bin"
def rawMu : Nat := angleNat% "packed/p324/mu.bin"

def trial := piece 327 24 319 317 1877811259 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5941645383154584408049329785403886896463913778066972939238938979494069564534173009166465800530721364891955758441553408,2548073421223958519600717320797022066827290883864061093963443756193365077758544709665915298742553498007449934644766875772032,334158033561738578486810273139275433494094265809377447636069434889972167557506745368019387713869376637021353092818528055234858892273920⟩
theorem actual : trial.Checks (limits.errors 703 327) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P324

namespace P323
def rawL : Nat := angleNat% "packed/p323/l.bin"
def rawR : Nat := angleNat% "packed/p323/r.bin"
def rawQ : Nat := angleNat% "packed/p323/q.bin"
def rawB : Nat := angleNat% "packed/p323/b.bin"
def rawP : Nat := angleNat% "packed/p323/p.bin"
def rawMu : Nat := angleNat% "packed/p323/mu.bin"

def trial := piece 335 24 320 319 1830790129 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨957925078541491182927345301005817029917275284895810903736449612976073947405493128751897269963830794972698127394105344,417808844103011543794471823738368349195739990226366786267815041908757613131827997283068718762002432245081166942544519605216,342164430067845863784779565415489322717731426929416549553609817731739829876000079760855674498014257461558276403385665094303708673315840⟩
theorem actual : trial.Checks (limits.errors 703 335) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P323

namespace P322
def rawL : Nat := angleNat% "packed/p322/l.bin"
def rawR : Nat := angleNat% "packed/p322/r.bin"
def rawQ : Nat := angleNat% "packed/p322/q.bin"
def rawB : Nat := angleNat% "packed/p322/b.bin"
def rawP : Nat := angleNat% "packed/p322/p.bin"
def rawMu : Nat := angleNat% "packed/p322/mu.bin"

def trial := piece 335 24 324 320 1785241035 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1512897180857414357039889326080690396348812224257915337994300738873279548242136859319032020596824619489424063061037312,673149086110492752471008985365719803415064972702752158807149314443020343119877213437444807066614227293202505571006388052736,299271696457690212081339512527412001147215422141274712322064592554296444608984166742913795090858698874762944172921850234352497860316672⟩
theorem actual : trial.Checks (limits.errors 703 335) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P322

namespace P321
def rawL : Nat := angleNat% "packed/p321/l.bin"
def rawR : Nat := angleNat% "packed/p321/r.bin"
def rawQ : Nat := angleNat% "packed/p321/q.bin"
def rawB : Nat := angleNat% "packed/p321/b.bin"
def rawP : Nat := angleNat% "packed/p321/p.bin"
def rawMu : Nat := angleNat% "packed/p321/mu.bin"

def trial := piece 335 24 326 324 1741087925 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2404282586045038683380629333337141354769821299910023910596206344472762011303204885952292301563628295317797178305036672,1078753733697400773607108245727444388601293661118569954062004157834759782599664164541282828866515835732568876773096300683296,200072972581861971319842698503442970334720250084544810434101330111787196558834845557649621415279177633156491267165012209872466820417280⟩
theorem actual : trial.Checks (limits.errors 703 335) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P321

namespace P320
def rawL : Nat := angleNat% "packed/p320/l.bin"
def rawR : Nat := angleNat% "packed/p320/r.bin"
def rawQ : Nat := angleNat% "packed/p320/q.bin"
def rawB : Nat := angleNat% "packed/p320/b.bin"
def rawP : Nat := angleNat% "packed/p320/p.bin"
def rawMu : Nat := angleNat% "packed/p320/mu.bin"

def trial := piece 335 24 327 326 1698349824 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3830538657386338418029700947198043841511321143173162791968927276868705303002918960173152939331729229545877563468652416,1725908193865002738501483936388371200435141036491133780370085780437060385254363367153269183133881540706619717461974999229184,204377871446562038944128906486326304256541291102723888758371245579896980396883217282628763819570005698262987681474400218822897738645504⟩
theorem actual : trial.Checks (limits.errors 703 335) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P320

namespace P319
def rawL : Nat := angleNat% "packed/p319/l.bin"
def rawR : Nat := angleNat% "packed/p319/r.bin"
def rawQ : Nat := angleNat% "packed/p319/q.bin"
def rawB : Nat := angleNat% "packed/p319/b.bin"
def rawP : Nat := angleNat% "packed/p319/p.bin"
def rawMu : Nat := angleNat% "packed/p319/mu.bin"

def trial := piece 335 24 329 327 1656724573 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6060969391299613473268179643471437914655376035327255084236736583475660147871318290276334285320484491013242862723049856,2759034791711848962261584192986137583644908355049821879131275424185505387936320816697626564264348013213313857299760155236608,201226879809768132479600701169910459049703237142201762098282130545963099571629751367367388929360429518992995799749758097065995486398208⟩
theorem actual : trial.Checks (limits.errors 703 335) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P319

namespace P318
def rawL : Nat := angleNat% "packed/p318/l.bin"
def rawR : Nat := angleNat% "packed/p318/r.bin"
def rawQ : Nat := angleNat% "packed/p318/q.bin"
def rawB : Nat := angleNat% "packed/p318/b.bin"
def rawP : Nat := angleNat% "packed/p318/p.bin"
def rawMu : Nat := angleNat% "packed/p318/mu.bin"

def trial := piece 343 24 333 329 1616195912 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1053950134186664106545551933757980831421693806482426670639102751143339381772842339055916709879751754146057696100641664,492532419906609016063502629492333511043946504158127392888462117976388622546323901047402879477301398885330311025695428126944,179672569864996588814544232241502025578372989336008158906887234383020703818218207969137345579369426582310823093901843445920266201921536⟩
theorem actual : trial.Checks (limits.errors 703 343) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P318

namespace P317
def rawL : Nat := angleNat% "packed/p317/l.bin"
def rawR : Nat := angleNat% "packed/p317/r.bin"
def rawQ : Nat := angleNat% "packed/p317/q.bin"
def rawB : Nat := angleNat% "packed/p317/b.bin"
def rawP : Nat := angleNat% "packed/p317/p.bin"
def rawMu : Nat := angleNat% "packed/p317/mu.bin"

def trial := piece 343 24 334 333 1577017317 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1718878768768725607846057648289729889687705553067042066735368449888171513757822701888085793755357047877150200090213632,806084954743405394530461138851337126520140749400460945321440750142202889509748702977422516363296129626992637379090262535648,142141199581753637455494425274790768099927438521504852990401178081274641965689878010261148165997048982182486360537462479850496975224832⟩
theorem actual : trial.Checks (limits.errors 703 343) :=
  Compact.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P317

end MigrationWitness
