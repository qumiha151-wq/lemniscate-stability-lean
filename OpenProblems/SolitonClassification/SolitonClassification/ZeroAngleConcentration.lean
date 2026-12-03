import SolitonClassification.ZeroAngleRegular

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold (basis matrixOp)
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false

private theorem root_distance_control
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {θ : ℝ} {u v : Triple} (hu : u∈closedBall center radius) (hv : v∈closedBall center radius)
    (hz : residual θ u=0) :
    (3/10:ℝ)*‖u-v‖≤‖matrixOp P (residual θ v)‖ := by
  let B := matrixOp P
  let T := fun z : Triple => z-B (residual θ z)
  have diff (z : Triple) (h : z∈closedBall center radius) :
      HasFDerivAt T (ContinuousLinearMap.id ℝ Triple-B.comp (shotJacobian z)) z := by
    have d := (residual_hasStrictFDerivAt θ (positive_time h) (by norm_num : (0:ℝ)<1/100)
      (fun _ hs=>track_tube J h hs)).hasFDerivAt
    exact (hasFDerivAt_id z).sub (B.hasFDerivAt.comp z d)
  have contraction : ‖T u-T v‖≤(7/10:ℝ)*‖u-v‖ :=
    (convex_closedBall center radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z h=> (diff z h).hasFDerivWithinAt) (fun _ h=>track_contraction J h) hv hu
  have tri : ‖T u-v‖≤‖T u-T v‖+‖T v-v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have fixed : T u=u := by simp [T,hz]
  have rem : ‖T v-v‖=‖B (residual θ v)‖ := by simp [T]
  rw [fixed,rem] at tri;rw [fixed] at contraction
  dsimp [B] at tri
  linarith

theorem root_parameters_lipschitz_refined
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {θ φ : ℝ} {u v : Triple} (hu : u∈closedBall center radius) (hv : v∈closedBall center radius)
    (hz : residual θ u=0) (hy : residual φ v=0) : ‖u-v‖≤(19/20:ℝ)*|θ-φ| := by
  have h0 : rotatingV (seed v) (v 2)=0 := congrFun hy 0
  have h1 : rotatingQ (seed v) (v 2)=0 := congrFun hy 1
  have h2 : rotatingAngle (seed v) (v 2)=φ := sub_eq_zero.mp (congrFun hy 2)
  have b : ‖matrixOp P (residual θ v)‖≤(57/200:ℝ)*|θ-φ| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change |P i 0*rotatingV (seed v) (v 2)+P i 1*rotatingQ (seed v) (v 2)+
      P i 2*(rotatingAngle (seed v) (v 2)-θ)|≤_
    rw [h0,h1,h2];simp only [mul_zero,add_zero,zero_add,abs_mul,abs_sub_comm φ θ]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    fin_cases i <;> norm_num [P,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  linarith [root_distance_control J hu hv hz]

theorem root_parameters_lipschitz
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {θ φ : ℝ} {u v : Triple} (hu : u∈closedBall center radius) (hv : v∈closedBall center radius)
    (hz : residual θ u=0) (hy : residual φ v=0) : ‖u-v‖≤|θ-φ| := by
  linarith [root_parameters_lipschitz_refined J hu hv hz hy,abs_nonneg (θ-φ)]

theorem zero_root_near_center
    (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) : ‖u-center‖≤1/10^9 := by
  have hc := C.endpoint _ initial_center
  let z := rotatingTrajectory (seed center) (center 2)
  have v := hc 1;have q := hc 3;have a := hc 5
  change (boxFn centerEnd 1).Contains mesh (z 1) at v
  change (boxFn centerEnd 3).Contains mesh (z 3) at q
  change (boxFn centerEnd 5).Contains mesh (z 5) at a
  norm_num [boxFn,centerEnd,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at v q a
  have e : ‖matrixOp P (residual 0 center)‖≤1/10^12 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/10^12)).mpr
    intro i
    change |P i 0*(8*z 1)+P i 1*z 3+P i 2*(z 5-0)|≤1/10^12
    rw [abs_le]
    fin_cases i <;> norm_num [P,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> constructor <;> linarith
  have b := root_distance_control J hu (Metric.mem_closedBall_self (by norm_num [radius])) hz
  linarith

#print axioms root_parameters_lipschitz
#print axioms zero_root_near_center
end ClosedSimilarity.AxisReturn.ZeroAngle
