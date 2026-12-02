import SolitonClassification.AxisTerminalBoxes
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace ClosedSimilarity.AxisReturn.AxisRootProfile0
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open SolitonClassification.Reflected (Box BoxContains boxFn mesh)
open Sixfold (basis matrixOp)
open MatrixCertificate (near jacBall)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def center : Triple := ![0.38115134452992677,0.4758951071838589,5.678811926179485]
def radius : ℝ := 1/2^30
def winding : ℤ := 1
def refQ : Fin 3 → Fin 3 → ℚ := ![![(-1109/2500),(-602157/100000),(16676/3125)],![(86221/50000),(88547/50000),(-20043/25000)],![(-5317/5000),(170717/50000),(-57609/25000)]]
def P : Fin 3 → Fin 3 → ℝ := ![![(-10333/100000),(33409/100000),(-35551/100000)],![(37117/100000),(51503/100000),(34017/50000)],![(59763/100000),(30447/50000),(14763/20000)]]
def R (i j : Fin 3) : ℝ := (refQ i j:ℝ)
def centerEnd : Box := ⟨#[⟨-23043641052054031850640882453,7107303121⟩,⟨141118364193113,2468519954⟩,⟨7818724776836848504133144350,6213594198⟩,⟨-256200014431991,7147606654⟩,⟨0,762522⟩,⟨31415926535897412123817277844,3518657563⟩],rfl⟩
def stateEnd : Box := ⟨#[⟨-23043641052054031850640882482,112564368094985056708361⟩,⟨141118364193167,39151392101066983714004⟩,⟨7818724776836848504133144377,99950683288307833311378⟩,⟨-256200014432061,114737409717346187346950⟩,⟨0,761000001522⟩,⟨31415926535897412123817277675,55478130978568067533700⟩],rfl⟩
def dEnd : Box := ⟨#[⟨12350715985215596472742338578,799651865921487845264900⟩,⟨-554497370586706821389063612,304506737168675593081508⟩,⟨19056776071632094044391942063,986292472672402201534845⟩,⟨17244179746343099796748271004,1060581203659497837698536⟩,⟨0,761000000001522⟩,⟨-10633967678441310800147853733,343714404571294022882410⟩],rfl⟩
def kEnd : Box := ⟨#[⟨8092295216019670829800421884,566430539003569956846789⟩,⟨-7526968367380565027378924082,230654003000166298704523⟩,⟨16980078653910874799893863193,686881920752059281758464⟩,⟨17709353431416851988718403856,725029129443119109622581⟩,⟨0,761000000001522⟩,⟨34143416966711324927479632523,209337270560984893922364⟩],rfl⟩
def eps : ℝ := 112897/1000000000000000000
def eQ : ℚ := 24571/100000000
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
  apply MatrixCertificate.root winding center radius eps (377/12500000) (eQ:ℝ) (14763/20000) P R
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
    rw [show center 2=5.678811926179485 by rfl] at l
    norm_num [radius] at l;linarith
  · exact tube
  · exact center_residual hc
  · intro u hu i j;exact MatrixCertificate.near_sound (MatrixCertificate.jacBall_sound u (hb u hu) (hd u hu) (hk u hu) i j) (concrete_entries i j)
#print axioms concrete_entries
#print axioms root_from_terminal_boxes
end ClosedSimilarity.AxisReturn.AxisRootProfile0
