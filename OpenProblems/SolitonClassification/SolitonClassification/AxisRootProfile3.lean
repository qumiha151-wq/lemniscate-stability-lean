import SolitonClassification.AxisTerminalBoxes
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace ClosedSimilarity.AxisReturn.AxisRootProfile3
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open SolitonClassification.Reflected (Box BoxContains boxFn mesh)
open Sixfold (basis matrixOp)
open MatrixCertificate (near jacBall)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def center : Triple := ![1.699753926571124,2.0225831990076477,9.012006798306977]
def radius : ℝ := 1/2^36
def winding : ℤ := -2
def refQ : Fin 3 → Fin 3 → ℚ := ![![(10387/1250),(12451/12500),(-503/100000)],![(72777/25000),(135643/12500),(-999/3125)],![(-315723/100000),(-447409/100000),(-25461/20000)]]
def P : Fin 3 → Fin 3 → ℝ := ![![(12487/100000),(-1057/100000),(27/12500)],![(-1931/50000),(4339/50000),(-541/25000)],![(-8697/50000),(-6969/25000),(-71483/100000)]]
def R (i j : Fin 3) : ℝ := (refQ i j:ℝ)
def centerEnd : Box := ⟨#[⟨-12730527798768935068336793316,887675730749⟩,⟨-86639156349552,200674104955⟩,⟨10366293971107949291885616129,742162935934⟩,⟨-399308025054387,1004924582214⟩,⟨0,1210416⟩,⟨-62831853071795684318159643854,499049697345⟩],rfl⟩
def stateEnd : Box := ⟨#[⟨-12730527798768935068336793351,630680025887524725419952⟩,⟨-86639156349568,142592930541701421399446⟩,⟨10366293971107949291885616200,527631804048806497625589⟩,⟨-399308025054623,714302786837735525719180⟩,⟨0,1208000002416⟩,⟨-62831853071795684318159644804,354470674328027381127568⟩],rfl⟩
def dEnd : Box := ⟨#[⟨62075725084741344910961346027,9998249428825940430143531⟩,⟨10387001594907180240902843599,2691817234650323099111467⟩,⟨-65699337990587619712095154124,11219831584073560553487008⟩,⟨29110766169169997854314453214,14551750235746403752495696⟩,⟨0,1208000000002416⟩,⟨-31572301705877316094986666738,4778651813067725530674855⟩],rfl⟩
def kEnd : Box := ⟨#[⟨98811137971620710164881271888,17097847402555987683033287⟩,⟨1245103382743247289677486572,4696294899196360282715661⟩,⟨-20454168068621204594466862490,18930515060121396702277400⟩,⟨108514437923536097088975031332,22634035129813907273623800⟩,⟨0,1208000000002416⟩,⟨-44740886704776675038441212568,8175942661024510032609915⟩],rfl⟩
def eps : ℝ := 2171/31250000000000000
def eQ : ℚ := 15039/4000000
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
  apply MatrixCertificate.root winding center radius eps (11599/300000000) (eQ:ℝ) (71483/100000) P R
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
    rw [show center 2=9.012006798306977 by rfl] at l
    norm_num [radius] at l;linarith
  · exact tube
  · exact center_residual hc
  · intro u hu i j;exact MatrixCertificate.near_sound (MatrixCertificate.jacBall_sound u (hb u hu) (hd u hu) (hk u hu) i j) (concrete_entries i j)
#print axioms concrete_entries
#print axioms root_from_terminal_boxes
end ClosedSimilarity.AxisReturn.AxisRootProfile3
