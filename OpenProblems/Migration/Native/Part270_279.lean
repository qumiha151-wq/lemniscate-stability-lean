import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P279
def rawL : Nat := angleNat% "packed/p279/l.bin"
def rawR : Nat := angleNat% "packed/p279/r.bin"
def rawQ : Nat := angleNat% "packed/p279/q.bin"
def rawB : Nat := angleNat% "packed/p279/b.bin"
def rawP : Nat := angleNat% "packed/p279/p.bin"
def rawMu : Nat := angleNat% "packed/p279/mu.bin"

def trial := piece 439 26 430 430 632851332 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10417837336398927945888342832826905055342122635637173742938539635090190827175545554871114604602191655609688385977344,8298506830026250509926004789470608029318514782258916387165458518721916588447710064156169275868165091411336255816743429152,178511310754351600764517301216112550175142106614186155775829967053692538860782873443910710464239150510577444020657456261570298822656⟩
theorem actual : trial.Checks (limits.errors 703 439) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P279

namespace P278
def rawL : Nat := angleNat% "packed/p278/l.bin"
def rawR : Nat := angleNat% "packed/p278/r.bin"
def rawQ : Nat := angleNat% "packed/p278/q.bin"
def rawB : Nat := angleNat% "packed/p278/b.bin"
def rawP : Nat := angleNat% "packed/p278/p.bin"
def rawMu : Nat := angleNat% "packed/p278/mu.bin"

def trial := piece 439 26 430 430 622418323 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10601015737539457138937828458311496327410514878644918472907422163088097252380679828521648598546833271665904576609280,8469120862327278401822052783490716071394173509917984158639695555013614039134610729810769883440780397853003202398007616896,174283310316991525558825273089970186173961316844527835454021457989527261161876732987239338600749800123910889323608925648215957612544⟩
theorem actual : trial.Checks (limits.errors 703 439) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P278

namespace P277
def rawL : Nat := angleNat% "packed/p277/l.bin"
def rawR : Nat := angleNat% "packed/p277/r.bin"
def rawQ : Nat := angleNat% "packed/p277/q.bin"
def rawB : Nat := angleNat% "packed/p277/b.bin"
def rawP : Nat := angleNat% "packed/p277/p.bin"
def rawMu : Nat := angleNat% "packed/p277/mu.bin"

def trial := piece 439 26 429 430 612763974 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨10613370684070250513177175606866961149651435652597485434041170426930216017655133980784600070459056155942012926593024,8452384225384534604154224386937936052334167758861989062036004852674426889386603044451247789135668047621334432502243492416,199243646930468250627114714564237099501431421361220647513212174011845788699918223536619802514184425461259124259724739688833177342976⟩
theorem actual : trial.Checks (limits.errors 703 439) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P277

namespace P276
def rawL : Nat := angleNat% "packed/p276/l.bin"
def rawR : Nat := angleNat% "packed/p276/r.bin"
def rawQ : Nat := angleNat% "packed/p276/q.bin"
def rawB : Nat := angleNat% "packed/p276/b.bin"
def rawP : Nat := angleNat% "packed/p276/p.bin"
def rawMu : Nat := angleNat% "packed/p276/mu.bin"

def trial := piece 447 26 433 429 603741738 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1467362605609798696352326784223984895494724605064078412059139366530827850613338427046612162009563860604099347961728,1227859967995255102581862182404317419874646557444205034691744216150082444677278005235640124188661283125446905825792224352,159332169358903745453209973934004702208748339919174763030030808534981142218990340550489958866502182978028380584210952378604998896640⟩
theorem actual : trial.Checks (limits.errors 703 447) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P276

namespace P275
def rawL : Nat := angleNat% "packed/p275/l.bin"
def rawR : Nat := angleNat% "packed/p275/r.bin"
def rawQ : Nat := angleNat% "packed/p275/q.bin"
def rawB : Nat := angleNat% "packed/p275/b.bin"
def rawP : Nat := angleNat% "packed/p275/p.bin"
def rawMu : Nat := angleNat% "packed/p275/mu.bin"

def trial := piece 447 26 433 433 595122428 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1557936937611975058714172181601810132337019156735229071259835242373746952164177736477996659623936391014888889047040,1294381240460967584861671376853803434384135293250625046694699415699234891295563819294946091402900559188538667658218837504,87621577622475913656407516471502347434106165825375871183920955602425247195731752054359539062615898180529698864933291553249254176768⟩
theorem actual : trial.Checks (limits.errors 703 447) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P275

namespace P274
def rawL : Nat := angleNat% "packed/p274/l.bin"
def rawR : Nat := angleNat% "packed/p274/r.bin"
def rawQ : Nat := angleNat% "packed/p274/q.bin"
def rawB : Nat := angleNat% "packed/p274/b.bin"
def rawP : Nat := angleNat% "packed/p274/p.bin"
def rawMu : Nat := angleNat% "packed/p274/mu.bin"

def trial := piece 447 26 434 433 587125142 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2083891553403918506862377507978919966907139503325621915852944634704602468915829728808388613145893148735976598716928,1685270791623943431485221419520519576576198298394737566463475242980556923821828476909629951588578748957600064642221725376,88114703839542504546352501299578291278505627771052765011684957566451977160379612537325629996079961475840462052167207008810396082176⟩
theorem actual : trial.Checks (limits.errors 703 447) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P274

namespace P273
def rawL : Nat := angleNat% "packed/p273/l.bin"
def rawR : Nat := angleNat% "packed/p273/r.bin"
def rawQ : Nat := angleNat% "packed/p273/q.bin"
def rawB : Nat := angleNat% "packed/p273/b.bin"
def rawP : Nat := angleNat% "packed/p273/p.bin"
def rawMu : Nat := angleNat% "packed/p273/mu.bin"

def trial := piece 447 26 437 434 579659584 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3630144633628301121561524645914296302103794676460132561634843346613395817927692642131441390846163914396383940992512,2924198211120461429044759733311042720027454530857501805961371635774284401722605614221552309729598847655029528565491576480,83541385358845822338348580884986276029730251783547397025486044985167782372881169731331872951167235922999697420211067992470409838592⟩
theorem actual : trial.Checks (limits.errors 703 447) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P273

namespace P272
def rawL : Nat := angleNat% "packed/p272/l.bin"
def rawR : Nat := angleNat% "packed/p272/r.bin"
def rawQ : Nat := angleNat% "packed/p272/q.bin"
def rawB : Nat := angleNat% "packed/p272/b.bin"
def rawP : Nat := angleNat% "packed/p272/p.bin"
def rawMu : Nat := angleNat% "packed/p272/mu.bin"

def trial := piece 455 26 442 437 572457725 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨971224727414330314910613589283464486450685501709478642000361502103731085859713364357041863059746971573544924751488,801984666507598763478840898255922009284638307968611281580797685496461753832153583356652889160206627512930567589156942496,63613813214242912397048630055551390669321603174506765869218210756381327571066998228913327459844229242168339247888041663570696082944⟩
theorem actual : trial.Checks (limits.errors 703 455) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P272

namespace P271
def rawL : Nat := angleNat% "packed/p271/l.bin"
def rawR : Nat := angleNat% "packed/p271/r.bin"
def rawQ : Nat := angleNat% "packed/p271/q.bin"
def rawB : Nat := angleNat% "packed/p271/b.bin"
def rawP : Nat := angleNat% "packed/p271/p.bin"
def rawMu : Nat := angleNat% "packed/p271/mu.bin"

def trial := piece 455 26 443 442 565742449 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1701395351814074568394815835792061749359419045497643459197545252707854679569904614580493936293653830114619593430144,1424165392608652561131995203895798091812903341856466250955910221739159032271221418696334203914155472031489263505580573216,47624785745951115901567263543070287843710029900882182671461166153108848076768866137236181932496935678164332550531194821189351945472⟩
theorem actual : trial.Checks (limits.errors 703 455) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P271

namespace P270
def rawL : Nat := angleNat% "packed/p270/l.bin"
def rawR : Nat := angleNat% "packed/p270/r.bin"
def rawQ : Nat := angleNat% "packed/p270/q.bin"
def rawB : Nat := angleNat% "packed/p270/b.bin"
def rawP : Nat := angleNat% "packed/p270/p.bin"
def rawMu : Nat := angleNat% "packed/p270/mu.bin"

def trial := piece 455 26 446 443 559424319 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2935826803628744550143434957149087754054477499811831254350061294979200666135928025367132866852227614902618449756032,2465412316841803927885390982904311674604016174780611967061834789792495392861303067839041603870706664673304830375376369888,49249087320699140432297648892934000560405810704571644639240273383121465344693526327912991113175476141064362044139412230802048936448⟩
theorem actual : trial.Checks (limits.errors 703 455) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P270

end MigrationWitness
