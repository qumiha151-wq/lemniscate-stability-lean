import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P269
def rawL : Nat := angleNat% "packed/p269/l.bin"
def rawR : Nat := angleNat% "packed/p269/r.bin"
def rawQ : Nat := angleNat% "packed/p269/q.bin"
def rawB : Nat := angleNat% "packed/p269/b.bin"
def rawP : Nat := angleNat% "packed/p269/p.bin"
def rawMu : Nat := angleNat% "packed/p269/mu.bin"

def trial := piece 463 26 447 446 553268511 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨797868846236070376829441277534793791561978820253095112361903323668110884919136222655314838556096782625674901461888,681658471777933118564406724056284788518700099393355384257635055365513715132552177867812983483769722660851535784327702304,53967420955589825741104382279569020444506368958786233255436169143625534041886006333532353430498902097754951111278454288409151201024⟩
theorem actual : trial.Checks (limits.errors 703 463) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P269

namespace P268
def rawL : Nat := angleNat% "packed/p268/l.bin"
def rawR : Nat := angleNat% "packed/p268/r.bin"
def rawQ : Nat := angleNat% "packed/p268/q.bin"
def rawB : Nat := angleNat% "packed/p268/b.bin"
def rawP : Nat := angleNat% "packed/p268/p.bin"
def rawMu : Nat := angleNat% "packed/p268/mu.bin"

def trial := piece 463 26 452 447 547512145 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨1288076345459252467770784905369995260960307423781239972880764932843450107857293257991469144707055794184213071569152,1115862064544896886928471144558991485709015575785874159448490444460626194992246101184290590789276687924374119851909807104,45781869516076101704968518299753544179285799621148772031021109007026717858758404021883424561645066888705070827879735172677152830720⟩
theorem actual : trial.Checks (limits.errors 703 463) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P268

namespace P267
def rawL : Nat := angleNat% "packed/p267/l.bin"
def rawR : Nat := angleNat% "packed/p267/r.bin"
def rawQ : Nat := angleNat% "packed/p267/q.bin"
def rawB : Nat := angleNat% "packed/p267/b.bin"
def rawP : Nat := angleNat% "packed/p267/p.bin"
def rawMu : Nat := angleNat% "packed/p267/mu.bin"

def trial := piece 463 26 454 452 541965183 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨2174829517094112205969608208996307252645895472673700017010285994776197747282449052614471153693816249371581309134336,1901018327649858287837127141066641055998449223575101887193559853977926963254586254182551650429347254911494771369183503616,31250658647439702578408467086537111654420142970775761153694827405107260826424063432015007736821998728500829898715268367755452937472⟩
theorem actual : trial.Checks (limits.errors 703 463) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P267

namespace P266
def rawL : Nat := angleNat% "packed/p266/l.bin"
def rawR : Nat := angleNat% "packed/p266/r.bin"
def rawQ : Nat := angleNat% "packed/p266/q.bin"
def rawB : Nat := angleNat% "packed/p266/b.bin"
def rawP : Nat := angleNat% "packed/p266/p.bin"
def rawMu : Nat := angleNat% "packed/p266/mu.bin"

def trial := piece 471 26 456 454 536549553 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨568184593509961572763722895352623797298126737029327692020916626619967204161433469689382072578449673164684295304960,510560341820639614061590224271428586310516291370360401990995996043297922912982431025161365769251624098271963492391921664,31786897913006773329688680891815378505496700214050846063114462681450844447179324396371118869789598966833096854685097801763004025088⟩
theorem actual : trial.Checks (limits.errors 703 471) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P266

namespace P265
def rawL : Nat := angleNat% "packed/p265/l.bin"
def rawR : Nat := angleNat% "packed/p265/r.bin"
def rawQ : Nat := angleNat% "packed/p265/q.bin"
def rawB : Nat := angleNat% "packed/p265/b.bin"
def rawP : Nat := angleNat% "packed/p265/p.bin"
def rawMu : Nat := angleNat% "packed/p265/mu.bin"

def trial := piece 471 26 458 456 531439150 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨871510890319157901852557294627995005775954582057083927117362606235359174205207162577546762703508710048648366484096,783215195230788065504080291148408422083470079942584594101877633338354645418438142928332422325162223348812708703683529248,31406515081260302590937150108168734045023089317851058318900668572270341348824929218272596623298447129553074359347339728737130960896⟩
theorem actual : trial.Checks (limits.errors 703 471) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P265

namespace P264
def rawL : Nat := angleNat% "packed/p264/l.bin"
def rawR : Nat := angleNat% "packed/p264/r.bin"
def rawQ : Nat := angleNat% "packed/p264/q.bin"
def rawB : Nat := angleNat% "packed/p264/b.bin"
def rawP : Nat := angleNat% "packed/p264/p.bin"
def rawMu : Nat := angleNat% "packed/p264/mu.bin"

def trial := piece 479 26 463 458 526328512 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨221772526031199496451790374941389823736394623726122461386460640764458670327423504943666405537905475234274117258368,205986905009912037769013772848153916198746512027412677893958241219183716057185527783913063547872230503661858986090344128,24488714516055338095611698978721443798706992703246603349039744584804245923284110444085964412513650529199339366548977347184119971840⟩
theorem actual : trial.Checks (limits.errors 703 479) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P264

namespace P263
def rawL : Nat := angleNat% "packed/p263/l.bin"
def rawR : Nat := angleNat% "packed/p263/r.bin"
def rawQ : Nat := angleNat% "packed/p263/q.bin"
def rawB : Nat := angleNat% "packed/p263/b.bin"
def rawP : Nat := angleNat% "packed/p263/p.bin"
def rawMu : Nat := angleNat% "packed/p263/mu.bin"

def trial := piece 479 26 465 463 521410341 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨334446750056009969923647553024337127062288421300897241013287651321088219199186306783998197373028396069579098860928,307974568943790051882651831760594075226578612842005934768975321499727160928079742529455268713564451753466650958185970656,15228339510863776742489120897404488687358983032125269511778287830221510851166767983903983559346384245258659096567191521421756036096⟩
theorem actual : trial.Checks (limits.errors 703 479) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P263

namespace P262
def rawL : Nat := angleNat% "packed/p262/l.bin"
def rawR : Nat := angleNat% "packed/p262/r.bin"
def rawQ : Nat := angleNat% "packed/p262/q.bin"
def rawB : Nat := angleNat% "packed/p262/b.bin"
def rawP : Nat := angleNat% "packed/p262/p.bin"
def rawMu : Nat := angleNat% "packed/p262/mu.bin"

def trial := piece 479 26 467 465 516578142 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨505776420588399829272028290456186406636806242232782514977669816809881787106088264785112009200683618336192175780480,472738285648157231511728103592408273763035503211668072988334205297280733683139861247030722718390495375469283537604589504,13931290296461054818394051606218478723142525641690088688398826124882332453778221414020009279888339037619136931107389267945906597376⟩
theorem actual : trial.Checks (limits.errors 703 479) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P262

namespace P261
def rawL : Nat := angleNat% "packed/p261/l.bin"
def rawR : Nat := angleNat% "packed/p261/r.bin"
def rawQ : Nat := angleNat% "packed/p261/q.bin"
def rawB : Nat := angleNat% "packed/p261/b.bin"
def rawP : Nat := angleNat% "packed/p261/p.bin"
def rawMu : Nat := angleNat% "packed/p261/mu.bin"

def trial := piece 479 26 468 467 511720996 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨768667290164150050575770893147723178590726448034799649936655979865037456355142451930154893844188721929498729473664,720086786557636709868404429557748674958343443700703149228934673381980679274840240108922987117889202098302849152056695808,14616600357810321185687050947274178998737093035353363228573882593385004014887039051288267743380589286449252292426928754539443527680⟩
theorem actual : trial.Checks (limits.errors 703 479) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) (by native_decide)
#print axioms actual
end P261

end MigrationWitness
