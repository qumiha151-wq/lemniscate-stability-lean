import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P242
def rawL : Nat := angleNat% "packed/p242/l.bin"
def rawR : Nat := angleNat% "packed/p242/r.bin"
def rawQ : Nat := angleNat% "packed/p242/q.bin"
def rawB : Nat := angleNat% "packed/p242/b.bin"
def rawP : Nat := angleNat% "packed/p242/p.bin"
def rawMu : Nat := angleNat% "packed/p242/mu.bin"

def trial := piece 519 26 506 504 411767142 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨21967058614449951061761698231503158290171660829959410959270974028500245418086207504541979588349269082951374314368,24377420219119034988704954478320344292777883083453128046060929638269987940737330791208901440347789878761342749347339936,574226442160470199802257597795250675436516056388228286479573027214122182386042940548141035647840038657082981787439225602795698688⟩
theorem actual : trial.Checks (limits.errors 703 519) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P242

namespace P241
def rawL : Nat := angleNat% "packed/p241/l.bin"
def rawR : Nat := angleNat% "packed/p241/r.bin"
def rawQ : Nat := angleNat% "packed/p241/q.bin"
def rawB : Nat := angleNat% "packed/p241/b.bin"
def rawP : Nat := angleNat% "packed/p241/p.bin"
def rawMu : Nat := angleNat% "packed/p241/mu.bin"

def trial := piece 519 26 510 506 405862579 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨29471348493647207857862912467523699184475516932736540037662793057661055489504800258080896988122539769173764401024,32669406728856192654735652166331946652277753365950069336795639613374130492197922639743977786019394332067142833844604672,401774999245783178650417045418494119768948967110176424208994800550104279525199808878222511164872306970652421066102242318475418112⟩
theorem actual : trial.Checks (limits.errors 703 519) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P241

namespace P240
def rawL : Nat := angleNat% "packed/p240/l.bin"
def rawR : Nat := angleNat% "packed/p240/r.bin"
def rawQ : Nat := angleNat% "packed/p240/q.bin"
def rawB : Nat := angleNat% "packed/p240/b.bin"
def rawP : Nat := angleNat% "packed/p240/p.bin"
def rawMu : Nat := angleNat% "packed/p240/mu.bin"

def trial := piece 519 26 512 510 400036881 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨36714357804549252686441856824925837972678287408810775804256937775491213081118241363721127566105475581034763494016,40877195481545428458172793599398032824627011341572963931117928439827495801469021762476103810046700760116270592891596032,262817043962384484225839776248598765624927769304780763752700747369219657481773534434439110954812225097427331944588467428708050176⟩
theorem actual : trial.Checks (limits.errors 703 519) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P240

namespace P239
def rawL : Nat := angleNat% "packed/p239/l.bin"
def rawR : Nat := angleNat% "packed/p239/r.bin"
def rawQ : Nat := angleNat% "packed/p239/q.bin"
def rawB : Nat := angleNat% "packed/p239/b.bin"
def rawP : Nat := angleNat% "packed/p239/p.bin"
def rawMu : Nat := angleNat% "packed/p239/mu.bin"

def trial := piece 527 26 513 512 394185630 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨8554760691830718006590834298998243984820111068406049092553256704635046019772315191768575815422354812018711053184,9751330959262512933852046240112591097066877844235766921819308873510086783841602987062763590257952361955862628755025728,245265349471771038398910973224160325861448015860647271767870544138045210170382989197054635377135738770858747509936319817733467136⟩
theorem actual : trial.Checks (limits.errors 703 527) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P239

namespace P238
def rawL : Nat := angleNat% "packed/p238/l.bin"
def rawR : Nat := angleNat% "packed/p238/r.bin"
def rawQ : Nat := angleNat% "packed/p238/q.bin"
def rawB : Nat := angleNat% "packed/p238/b.bin"
def rawP : Nat := angleNat% "packed/p238/p.bin"
def rawMu : Nat := angleNat% "packed/p238/mu.bin"

def trial := piece 527 26 515 513 388179546 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨11196900575266934414359719122410204244534378505099843318390645223953875467468060148605202997517827355124069857280,12739373157539392915976886417286296502089631550754019159472143764436897473352964477818734046408945294107803281980253664,229080625264239855454002804725237921583387855136675168791103557225475659401411317375198420024491240072098048257402698005536531456⟩
theorem actual : trial.Checks (limits.errors 703 527) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P238

namespace P237
def rawL : Nat := angleNat% "packed/p237/l.bin"
def rawR : Nat := angleNat% "packed/p237/r.bin"
def rawQ : Nat := angleNat% "packed/p237/q.bin"
def rawB : Nat := angleNat% "packed/p237/b.bin"
def rawP : Nat := angleNat% "packed/p237/p.bin"
def rawMu : Nat := angleNat% "packed/p237/mu.bin"

def trial := piece 535 26 519 515 381817463 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2638858567703948476810416846473956162236415395003146588966556909594909144466195682182079110918645647426569746688,3122179685676471013844844662730867902079080090606516967574834128317294418849555223181681259355876874569139336248974560,157456483911687562170574453435584652261727917436803864319081746738521819989819279019297884108591511443528215132431953528104824832⟩
theorem actual : trial.Checks (limits.errors 703 535) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P237

namespace P236
def rawL : Nat := angleNat% "packed/p236/l.bin"
def rawR : Nat := angleNat% "packed/p236/r.bin"
def rawQ : Nat := angleNat% "packed/p236/q.bin"
def rawB : Nat := angleNat% "packed/p236/b.bin"
def rawP : Nat := angleNat% "packed/p236/p.bin"
def rawMu : Nat := angleNat% "packed/p236/mu.bin"

def trial := piece 535 26 518 519 375566353 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨3859963313103439470140977270311776916733655079433786136652695667673666826174558652530620832126194265109355454976,4480235465403719253104758608062544967224400711863524859230078439297958808319290140090494076379823333801901508635012256,154470194773718753019400506208340394679526820074071556968513891813360895789120786095389252567639787233052133221576929182982776064⟩
theorem actual : trial.Checks (limits.errors 703 535) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P236

namespace P235
def rawL : Nat := angleNat% "packed/p235/l.bin"
def rawR : Nat := angleNat% "packed/p235/r.bin"
def rawQ : Nat := angleNat% "packed/p235/q.bin"
def rawB : Nat := angleNat% "packed/p235/b.bin"
def rawP : Nat := angleNat% "packed/p235/p.bin"
def rawMu : Nat := angleNat% "packed/p235/mu.bin"

def trial := piece 535 26 520 518 369355784 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨5047288830712685573543005665890618090244637886244595069291659093424582558380343911134589931101744753430690908928,5884084479103039006652443893163437331809667443695303399535782905748255448865612057917720541043316206670569961057747392,169168219352221132582646017499627518836462351469961622379174493622222308620875338104054313905960809784948895731903260391148916736⟩
theorem actual : trial.Checks (limits.errors 703 535) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P235

end MigrationWitness
