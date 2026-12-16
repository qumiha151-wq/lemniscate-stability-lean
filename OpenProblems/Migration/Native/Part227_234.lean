import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P234
def rawL : Nat := angleNat% "packed/p234/l.bin"
def rawR : Nat := angleNat% "packed/p234/r.bin"
def rawQ : Nat := angleNat% "packed/p234/q.bin"
def rawB : Nat := angleNat% "packed/p234/b.bin"
def rawP : Nat := angleNat% "packed/p234/p.bin"
def rawMu : Nat := angleNat% "packed/p234/mu.bin"

def trial := piece 535 26 524 520 363188806 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨6500196098827280406432235209081280808931960366461282762103250301368066256126018424627129384403779187758346677888,7717284472560293069093820581933986233452606629984441816618849919864806891228095911544390289398316179046144892189195680,126183182112557067775479639090731883086625290621216774963745844363326577501798683629911465002541227651625584471628761560288342528⟩
theorem actual : trial.Checks (limits.errors 703 535) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P234

namespace P233
def rawL : Nat := angleNat% "packed/p233/l.bin"
def rawR : Nat := angleNat% "packed/p233/r.bin"
def rawQ : Nat := angleNat% "packed/p233/q.bin"
def rawB : Nat := angleNat% "packed/p233/b.bin"
def rawP : Nat := angleNat% "packed/p233/p.bin"
def rawMu : Nat := angleNat% "packed/p233/mu.bin"

def trial := piece 535 26 526 524 357186936 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨9303521924752031963420817226030227347637767202192924978380718278190407816918651565506565075377752865992069586048,10878194493646794328287706344794666784775324513195018734972793240586203520679919980202727228366368005909381251299600896,82847196420146895568805412713983971786068566488921042336534939791000661827117488914798646950995284631532445144246289612221235200⟩
theorem actual : trial.Checks (limits.errors 703 535) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P233

namespace P232
def rawL : Nat := angleNat% "packed/p232/l.bin"
def rawR : Nat := angleNat% "packed/p232/r.bin"
def rawQ : Nat := angleNat% "packed/p232/q.bin"
def rawB : Nat := angleNat% "packed/p232/b.bin"
def rawP : Nat := angleNat% "packed/p232/p.bin"
def rawMu : Nat := angleNat% "packed/p232/mu.bin"

def trial := piece 543 26 528 526 351300445 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2309977416466291980751956997487368763875041756500578761831814642330668586189237962267089012064332230819403825408,2781889727681631540133143423947842133315844699001484657977917340897988738125929840274411740242964440369944702040251488,74174568008084991072708890703840129899990841699501639627515581990501189769938140137739640272548574264013036367974706929128397824⟩
theorem actual : trial.Checks (limits.errors 703 543) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P232

namespace P231
def rawL : Nat := angleNat% "packed/p231/l.bin"
def rawR : Nat := angleNat% "packed/p231/r.bin"
def rawQ : Nat := angleNat% "packed/p231/q.bin"
def rawB : Nat := angleNat% "packed/p231/b.bin"
def rawP : Nat := angleNat% "packed/p231/p.bin"
def rawMu : Nat := angleNat% "packed/p231/mu.bin"

def trial := piece 543 26 529 528 345418790 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3230637783898624370471690806683684274683198967919056413065652081243435894895090803571666829591108026915172628864,3920312199369974942159089650825020564547438967054202114825129127847991233512293230513631925786833717626702443421240640,77454353143541043184950390472519605036039726774312736555112904253495855337731744199559065477580998688010136227517397131330869248⟩
theorem actual : trial.Checks (limits.errors 703 543) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P231

namespace P230
def rawL : Nat := angleNat% "packed/p230/l.bin"
def rawR : Nat := angleNat% "packed/p230/r.bin"
def rawQ : Nat := angleNat% "packed/p230/q.bin"
def rawB : Nat := angleNat% "packed/p230/b.bin"
def rawP : Nat := angleNat% "packed/p230/p.bin"
def rawMu : Nat := angleNat% "packed/p230/mu.bin"

def trial := piece 543 26 534 529 339675152 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨4822243010025738098395079568438436351901707404367652695095966957679931582721025903484598271598088823380006355712,5793286435292701110093064802578170879570231513549391380572386527181087507873856098922804410171750813871606020567071520,57360570944589303978205613212435940631591539881265146951856549216994598759647142613565604274168237456850126646323912515033112576⟩
theorem actual : trial.Checks (limits.errors 703 543) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P230

namespace P229
def rawL : Nat := angleNat% "packed/p229/l.bin"
def rawR : Nat := angleNat% "packed/p229/r.bin"
def rawQ : Nat := angleNat% "packed/p229/q.bin"
def rawB : Nat := angleNat% "packed/p229/b.bin"
def rawP : Nat := angleNat% "packed/p229/p.bin"
def rawMu : Nat := angleNat% "packed/p229/mu.bin"

def trial := piece 551 26 536 534 334078371 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1327250364675795460806334193536820636297812680782851553278309505786957052763479612229640540923201374642743382016,1654199772479147586895874729684029913299873955013850982764691924063510493348381076049960438909244440175234314845251296,39010811471828321650697267284740880980577650773359671542594708810706413784013517069567670884456715394197976116783675792870292224⟩
theorem actual : trial.Checks (limits.errors 703 551) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P229

namespace P228
def rawL : Nat := angleNat% "packed/p228/l.bin"
def rawR : Nat := angleNat% "packed/p228/r.bin"
def rawQ : Nat := angleNat% "packed/p228/q.bin"
def rawB : Nat := angleNat% "packed/p228/b.bin"
def rawP : Nat := angleNat% "packed/p228/p.bin"
def rawMu : Nat := angleNat% "packed/p228/mu.bin"

def trial := piece 551 26 537 536 328595830 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1886922524308069808802690973505866286811892584557099407144874308966914074484101916138545282048107198073282192512,2333222079356729346111127379141731678773087088330676082072329087149200782970811729998712559609662465386952937710041664,42349515519135985086790033286128906745667708530365756450380897794982998081154734097010100489040688051195791696489679583073179136⟩
theorem actual : trial.Checks (limits.errors 703 551) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P228

namespace P227
def rawL : Nat := angleNat% "packed/p227/l.bin"
def rawR : Nat := angleNat% "packed/p227/r.bin"
def rawQ : Nat := angleNat% "packed/p227/q.bin"
def rawB : Nat := angleNat% "packed/p227/b.bin"
def rawP : Nat := angleNat% "packed/p227/p.bin"
def rawMu : Nat := angleNat% "packed/p227/mu.bin"

def trial := piece 551 26 539 537 323132356 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2904365708752405015651668703671713561908770151566930967325857038804257379312719701115374312185684182867955915904,3609113383344370325325674038153162600885453378007042140103624392182156222358835112030914680990038364855123434199680320,41520375064528728127440213580733231929365300658647368718244780800818141948173500397232800229507687228966797108307108115499145216⟩
theorem actual : trial.Checks (limits.errors 703 551) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P227

end MigrationWitness
