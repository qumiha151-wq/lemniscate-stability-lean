import SolitonClassification.AxisTerminalBoxes
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace ClosedSimilarity.AxisReturn.AxisRootProfile1
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open SolitonClassification.Reflected (Box BoxContains boxFn mesh)
open Sixfold (basis matrixOp)
open MatrixCertificate (near jacBall)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def center : Triple := ![1.6742848235233003,1.993803785930267,6.498190601749599]
def radius : ℝ := 1/2^32
def winding : ℤ := -1
def refQ : Fin 3 → Fin 3 → ℚ := ![![(-451089/100000),(-443259/100000),(-10809/50000)],![(-26603/100000),(-190941/100000),(62717/100000)],![(25593/25000),(-124087/25000),(-79601/100000)]]
def P : Fin 3 → Fin 3 → ℝ := ![![(-19703/100000),(5221/50000),(6789/50000)],![(-183/10000),(-4053/25000),(-3069/25000)],![(-13929/100000),(114519/100000),(-6323/20000)]]
def R (i j : Fin 3) : ℝ := (refQ i j:ℝ)
def centerEnd : Box := ⟨#[⟨-7960076857927568192266935967,12627095572⟩,⟨35381263929096,2183598975⟩,⟨4683699026132911095903292061,10060460791⟩,⟨106733971379725,11793254242⟩,⟨0,872742⟩,⟨-31415926535898034709893885157,8284033479⟩],rfl⟩
def stateEnd : Box := ⟨#[⟨-7960076857927568192266935872,141094943497878993288577⟩,⟨35381263929083,24442899852131763999730⟩,⟨4683699026132911095903292122,113083985383267446264573⟩,⟨106733971380172,132420710376552738696059⟩,⟨0,871000001742⟩,⟨-31415926535898034709893885561,92327889651346792096178⟩],rfl⟩
def dEnd : Box := ⟨#[⟨-22708318149717247316064142102,746957937458072462479746⟩,⟨-5638609414693296835970224700,157991463074065277550740⟩,⟨32194211102768075481062457385,832841953873135811388401⟩,⟨-2660335705870256343272397163,1040732707441525369476994⟩,⟨0,871000000001742⟩,⟨10237204949605124401191392907,414444775162475806059147⟩],rfl⟩
def kEnd : Box := ⟨#[⟨-52949199921620642962464067257,1649857026964654436863118⟩,⟨-5540740382531438369866874514,351615013284278210474155⟩,⟨18490295892072931215462142416,1645517241459923769731844⟩,⟨-19094068239833669823906354007,1898999914732718593042676⟩,⟨0,871000000001742⟩,⟨-49634837038716496621231764927,951385058737705917875094⟩],rfl⟩
def eps : ℝ := 28307/1000000000000000000
def eQ : ℚ := 709/2500000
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
  apply MatrixCertificate.root winding center radius eps (9391/300000000) (eQ:ℝ) (114519/100000) P R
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
    rw [show center 2=6.498190601749599 by rfl] at l
    norm_num [radius] at l;linarith
  · exact tube
  · exact center_residual hc
  · intro u hu i j;exact MatrixCertificate.near_sound (MatrixCertificate.jacBall_sound u (hb u hu) (hd u hu) (hk u hu) i j) (concrete_entries i j)
#print axioms concrete_entries
#print axioms root_from_terminal_boxes
end ClosedSimilarity.AxisReturn.AxisRootProfile1
