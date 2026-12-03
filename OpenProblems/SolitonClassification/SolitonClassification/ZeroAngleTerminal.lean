import SolitonClassification.AxisTerminalBoxes
noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open SolitonClassification.Reflected (Box BoxContains boxFn mesh)
open Sixfold (basis matrixOp)
open MatrixCertificate (near jacBall)
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
def center : Triple := ![1.6548754598234365,1.8128252384140608,4.3391787008426892]
def radius : ℝ := 1/65536
def P : Fin 3 → Fin 3 → ℝ := ![![(384961/1000000),(-839/500000),(282987/1000000)],![(33941/1000000),(259517/1000000),(-130763/500000)],![(-251997/500000),(-391809/500000),(0)]]
def refQ : Fin 3 → Fin 3 → ℚ := ![![(206477/50000),(223421/50000),(13239/10000)],![(-66399/25000),(-287391/100000),(-2)],![(-52491/25000),(-121913/20000),(-181283/100000)]]
def errQ : Fin 3 → Fin 3 → ℚ := ![![(66481/500000),(227259/1000000),(82933/1000000)],![(21617/250000),(8639/62500),(51001/1000000)],![(16689/1000000),(707/20000),(13553/1000000)]]
def centerEnd : Box := ⟨#[⟨-18128252384140609570795682908,190198169374186⟩,⟨2536129542800,56742381339036⟩,⟨16548754598234367778758797488,209159515545564⟩,⟨-35738878984910,258180020786538⟩,⟨0,556000001112⟩,⟨-29667872038848,98841592531161⟩],rfl⟩
def stateEnd : Box := ⟨#[⟨-18128252384140609570795682904,135477113390367276009096095⟩,⟨2536129542710,40734494810240343753826534⟩,⟨16548754598234367778758797509,156487612121675715017116859⟩,⟨-35738878983842,191596216413821696895358155⟩,⟨0,556000001112⟩,⟨-29667872037885,69885120289951359821329204⟩],rfl⟩
def dEnd : Box := ⟨#[⟨-590300315337826326076297152,478669412515646883482908753⟩,⟨5161925100914709072386257854,166202336367279585324841128⟩,⟨-22168770602703109164729586120,803324986601432800566920586⟩,⟨-26559614843107656889951475637,864663793508830619668287538⟩,⟨0,556000000001112⟩,⟨-20996357818852680405504439161,166847599725967700780114371⟩],rfl⟩
def kEnd : Box := ⟨#[⟨9361258864089393760664575991,878036435582186435139483372⟩,⟨5585519466573169764438663551,284067717956618241090288192⟩,⟨-13167355929596384897285310757,1230275603566039233177909709⟩,⟨-28739131783329433586602986739,1382204432276328490501553183⟩,⟨0,556000000001112⟩,⟨-60956484770972486976165897071,353479132665909359892679720⟩],rfl⟩
theorem concrete_entries : ∀i j,near (jacBall stateEnd dEnd kEnd i j) (refQ i j) (errQ i j) := by intro i j;fin_cases i <;> fin_cases j <;> decide +kernel

theorem terminal_contraction {u : Triple} (hc : rotatingTrajectory (seed u) (u 2)∈outerTube)
    (hb : BoxContains stateEnd (rotatingTrajectory (seed u) (u 2)))
    (hd : BoxContains dEnd (column u (basis 0) (u 2))) (hk : BoxContains kEnd (column u (basis 1) (u 2))) :
    ‖ContinuousLinearMap.id ℝ Triple-(matrixOp P).comp (shotJacobian u)‖≤7/10 := by
  have x (i j : Fin 3) : |shotJacobian u (basis j) i-(refQ i j:ℝ)| ≤ (errQ i j:ℝ) := by
    rw [jacobian_eq_endpointColumn u (basis j) hc]
    exact MatrixCertificate.near_sound (MatrixCertificate.jacBall_sound u hb hd hk i j) (concrete_entries i j)
  have e : ‖ContinuousLinearMap.id ℝ Triple-(matrixOp P).comp (shotJacobian u)‖≤3*(9/40:ℝ) := by
    apply MatrixCertificate.norm_le_three _ (by norm_num)
    intro i j
    have e0 := abs_le.mp (x 0 j);have e1 := abs_le.mp (x 1 j);have e2 := abs_le.mp (x 2 j)
    change |basis j i-(P i 0*shotJacobian u (basis j) 0 + P i 1*shotJacobian u (basis j) 1 + P i 2*shotJacobian u (basis j) 2)|≤9/40
    rw [abs_le]
    fin_cases i <;> fin_cases j <;>
      norm_num [refQ,errQ,P,basis,Pi.single_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at e0 e1 e2 ⊢ <;>
      constructor <;> linarith
  linarith

theorem terminal_shift {θ : ℝ} (hθ : |θ|≤radius)
    (hc : BoxContains centerEnd (rotatingTrajectory (seed center) (center 2))) :
    ‖matrixOp P (residual θ center)‖≤(3/10)*radius := by
  let z := rotatingTrajectory (seed center) (center 2)
  have v := hc 1;have q := hc 3;have a := hc 5
  change (boxFn centerEnd 1).Contains mesh (z 1) at v
  change (boxFn centerEnd 3).Contains mesh (z 3) at q
  change (boxFn centerEnd 5).Contains mesh (z 5) at a
  norm_num [boxFn,centerEnd,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at v q a
  apply (pi_norm_le_iff_of_nonneg (by norm_num [radius] : 0≤(3/10:ℝ)*radius)).mpr
  intro i
  change |P i 0*(8*z 1)+P i 1*z 3+P i 2*(z 5-θ)|≤(3/10)*radius
  rw [abs_le]
  norm_num [radius,abs_le] at hθ
  fin_cases i <;> norm_num [P,radius,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> constructor <;> linarith

theorem positive_time {u : Triple} (hu : u∈closedBall center radius) : 0<u 2 := by
  have h := (norm_le_pi_norm (u-center) 2).trans (show ‖u-center‖≤radius by simpa [Metric.mem_closedBall,dist_eq_norm] using hu)
  change |u 2-center 2|≤radius at h
  rw [show center 2=4.3391787008426892 by rfl] at h
  norm_num [radius,abs_le] at h
  linarith

def AllReturns : Prop := ∀θ : ℝ, |θ|≤radius → ∃u∈closedBall center radius,
  residual θ u=0 ∧ (∀w∈closedBall center radius,residual θ w=0 → w=u)

theorem uniform_root_from_terminal_boxes
    (tube : ∀u∈closedBall center radius,∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) (1/100))
    (hc : BoxContains centerEnd (rotatingTrajectory (seed center) (center 2)))
    (hb : ∀u∈closedBall center radius,BoxContains stateEnd (rotatingTrajectory (seed u) (u 2)))
    (hd : ∀u∈closedBall center radius,BoxContains dEnd (column u (basis 0) (u 2)))
    (hk : ∀u∈closedBall center radius,BoxContains kEnd (column u (basis 1) (u 2))) : AllReturns := by
  have con (u : Triple) (hu : u∈closedBall center radius) :
      ‖ContinuousLinearMap.id ℝ Triple-(matrixOp P).comp (shotJacobian u)‖≤7/10 :=
    terminal_contraction (outerTube_of_margin (tube u hu _ ⟨(positive_time hu).le,le_rfl⟩) (by simp)) (hb u hu) (hd u hu) (hk u hu)
  have c0 : center ∈closedBall center radius := Metric.mem_closedBall_self (by norm_num [radius])
  intro θ hθ
  apply exists_unique_zero_of_preconditioned_bounds (residual θ) shotJacobian (matrixOp P) center radius
    ((3/10)*radius) (7/10) (by norm_num [radius]) (by norm_num)
    (preconditioner_injective_of_defect _ _ ((con center c0).trans_lt (by norm_num)))
  · intro u hu
    exact (residual_hasStrictFDerivAt θ (positive_time hu) (by norm_num : (0:ℝ)<1/100) (tube u hu)).hasFDerivAt
  · intro u hu;simpa using con u hu
  · exact terminal_shift hθ hc
  · norm_num [radius]

#print axioms uniform_root_from_terminal_boxes
end ClosedSimilarity.AxisReturn.ZeroAngle
