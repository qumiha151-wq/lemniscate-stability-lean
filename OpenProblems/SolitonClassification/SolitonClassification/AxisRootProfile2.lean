import SolitonClassification.AxisTerminalBoxes
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace ClosedSimilarity.AxisReturn.AxisRootProfile2
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open SolitonClassification.Reflected (Box BoxContains boxFn mesh)
open Sixfold (basis matrixOp)
open MatrixCertificate (near jacBall)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def center : Triple := ![1.1202356876920174,1.3504867971136052,8.22362224888693]
def radius : ℝ := 1/2^35
def winding : ℤ := 2
def refQ : Fin 3 → Fin 3 → ℚ := ![![(384401/25000),(181137/12500),(516517/100000)],![(-23466/3125),(-353241/100000),(-125417/100000)],![(-24791/5000),(-1025709/100000),(-14421/6250)]]
def P : Fin 3 → Fin 3 → ℝ := ![![(-797/12500),(-26437/100000),(97/100000)],![(-7513/50000),(-13349/100000),(-1319/5000)],![(5031/6250),(116149/100000),(36861/50000)]]
def R (i j : Fin 3) : ℝ := (refQ i j:ℝ)
def centerEnd : Box := ⟨#[⟨-23073638625990384276504789643,344792267779⟩,⟨409481551902642,120812619821⟩,⟨9769447619116474440669626459,329901154738⟩,⟨-1119463705829447,380403771546⟩,⟨0,1104204⟩,⟨62831853071794302779692141594,169383857351⟩],rfl⟩
def stateEnd : Box := ⟨#[⟨-23073638625990384276504789521,353543560981673987820832⟩,⟨409481551902130,123890139162824269830302⟩,⟨9769447619116474440669626702,338593925755911836519488⟩,⟨-1119463705828345,390375732618304902140395⟩,⟨0,1102000002204⟩,⟨62831853071794302779692143404,173617909867349389532508⟩],rfl⟩
def dEnd : Box := ⟨#[⟨-36907349362036991478456319482,7290723927728667678574084⟩,⟨19220043773718156549956476742,2914213030863523192653956⟩,⟨-65885618181972444256167129476,9382328322226238617565948⟩,⟨-75091197279063130776795193368,10004606257564796283173512⟩,⟨0,1102000000002204⟩,⟨-49582041102836974885938627097,2911967824763602286396236⟩],rfl⟩
def kEnd : Box := ⟨#[⟨-677427930498030169267018087,6656351364550838668810452⟩,⟨18113705509773259176967112346,2500740335175960490438890⟩,⟨-4830861887897394612851241017,7267391373785686462472237⟩,⟨-35324057679478711280793451818,8021195740060128829853360⟩,⟨0,1102000000002204⟩,⟨-102570945092401030787836331928,2678728371867645664447551⟩],rfl⟩
def eps : ℝ := 163841/500000000000000000
def eQ : ℚ := 58409/25000000
theorem concrete_entries : ∀i j,near (jacBall stateEnd dEnd kEnd i j) (refQ i j) eQ := by decide +kernel
theorem center_residual (hc : BoxContains centerEnd (rotatingTrajectory (seed center) (center 2))) :
    ∀i : Fin 3,|residual ((winding:ℝ)*Real.pi) center i|≤eps := by
  let z := rotatingTrajectory (seed center) (center 2)
  have v := hc 1;have q := hc 3;have a := hc 5
  change (boxFn centerEnd 1).Contains mesh (z 1) at v
  change (boxFn centerEnd 3).Contains mesh (z 3) at q
  change (boxFn centerEnd 5).Contains mesh (z 5) at a
  norm_num [boxFn,centerEnd,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at v q a
  intro i;fin_cases i
  · change |8*z 1|≤eps;rw [abs_le];norm_num [eps];constructor <;> linarith
  · change |z 3|≤eps;rw [abs_le];norm_num [eps];constructor <;> linarith
  · change |z 5-(winding:ℝ)*Real.pi|≤eps;rw [abs_le];norm_num [eps,winding];constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
def conclusion : Prop := ∃u∈closedBall center radius,residual ((winding:ℝ)*Real.pi) u=0 ∧
    (∀w∈closedBall center radius,residual ((winding:ℝ)*Real.pi) w=0 → w=u) ∧
    IsClosedRotatingProfile (seed u) (2*u 2) ∧
    (∫s in 0..(2*u 2),rotatingK (seed u) s)=(winding:ℝ)*(2*Real.pi) ∧
    ∃X Y : ℝ → ℝ → ℝ,IsPureNormalElasticEvolution (2*u 2) X Y ∧
      (∀s,X 0 s=rotatingX (seed u) s ∧ Y 0 s=rotatingY (seed u) s) ∧
      (∀t,(∫s in 0..(2*u 2),curveSpeed (X t) (Y t) s)=dilationScale t*(2*u 2))
theorem root_from_terminal_boxes
    (tube : ∀u∈closedBall center radius,∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) (1/100))
    (hc : BoxContains centerEnd (rotatingTrajectory (seed center) (center 2)))
    (hb : ∀u∈closedBall center radius,BoxContains stateEnd (rotatingTrajectory (seed u) (u 2)))
    (hd : ∀u∈closedBall center radius,BoxContains dEnd (column u (basis 0) (u 2)))
    (hk : ∀u∈closedBall center radius,BoxContains kEnd (column u (basis 1) (u 2))) : conclusion := by
  apply MatrixCertificate.root winding center radius eps (3143/60000000) (eQ:ℝ) (116149/100000) P R
  · norm_num [radius]
  · norm_num [eps]
  · norm_num
  · norm_num [eQ]
  · norm_num
  · intro i j;fin_cases i <;> fin_cases j <;> norm_num [P]
  · intro i j;fin_cases i <;> fin_cases j <;> norm_num (config := {decide:=true}) [P,R,refQ,matrixOp,basis,Pi.single_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · norm_num [eQ]
  · norm_num [eps,radius]
  · intro u hu
    have e := (norm_le_pi_norm (u-center) 2).trans (show ‖u-center‖≤radius by simpa [Metric.mem_closedBall,dist_eq_norm] using hu)
    change |u 2-center 2|≤radius at e
    have l := (abs_le.mp e).1
    rw [show center 2=8.22362224888693 by rfl] at l
    norm_num [radius] at l;linarith
  · exact tube
  · exact center_residual hc
  · intro u hu i j;exact MatrixCertificate.near_sound (MatrixCertificate.jacBall_sound u (hb u hu) (hd u hu) (hk u hu) i j) (concrete_entries i j)
#print axioms concrete_entries
#print axioms root_from_terminal_boxes
end ClosedSimilarity.AxisReturn.AxisRootProfile2
