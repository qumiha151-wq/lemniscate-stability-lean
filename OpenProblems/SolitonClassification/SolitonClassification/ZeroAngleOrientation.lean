import SolitonClassification.ZeroAngleReverseSeam
import SolitonClassification.ZeroAngleOrigin

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false

private theorem reverse_distance (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u v : Triple} (hu : u∈closedBall center radius) (hv : v∈closedBall center radius) :
    ‖reverseSeed u-reverseSeed v‖≤750*‖u-v‖ := by
  have d:=endState_distance J hu hv
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i;fin_cases i
  · exact (norm_le_pi_norm (endState u-endState v) 2).trans d
  · change |-(endState u 0)-(-(endState v 0))|≤_
    rw [neg_sub_neg,abs_sub_comm]
    exact (norm_le_pi_norm (endState u-endState v) 0).trans d
  · change ‖(u-v) 2‖≤_
    linarith [norm_le_pi_norm (u-v) 2,norm_nonneg (u-v)]

private theorem roots_interior (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} {θ : ℝ} (angle : |θ|≤radius) (hu : u∈closedBall center radius) (hz : residual θ u=0) :
    u∈ball center radius := by
  obtain ⟨w,hw,z,_⟩:=of_two_tracks C J 0 (by norm_num [radius])
  have b:=zero_root_near_center C J hw z
  have c:=root_parameters_lipschitz_refined J hu hw hz z
  simp only [sub_zero] at c
  have t:=norm_sub_le_norm_sub_add_norm_sub u w center
  rw [Metric.mem_ball,dist_eq_norm]
  norm_num [radius] at angle ⊢
  linarith

/-- Within the full parameter interval the root at the negative target is the reversed arc. -/
theorem opposite_root (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {θ : ℝ} (angle : |θ|≤radius) {u v : Triple}
    (hu : u∈closedBall center radius) (hv : v∈closedBall center radius)
    (hz : residual θ u=0) (zv : residual (-θ) v=0) : reverseSeed u=v := by
  let I:=Icc (-radius) radius
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have ang (x : I) : |(x:ℝ)|≤radius := abs_le.mpr x.property
  let R (x : I) := Classical.choose (of_two_tracks C J x.val (ang x))
  have spec (x : I) : R x∈closedBall center radius ∧ residual x.val (R x)=0 ∧
      ∀w∈closedBall center radius,residual x.val w=0 → w=R x :=
    Classical.choose_spec (of_two_tracks C J x.val (ang x))
  let neg (x : I) : I := ⟨-(x:ℝ),by have q:=x.2;change -radius≤ -(x:ℝ) ∧ -(x:ℝ)≤radius;constructor <;> linarith [q.1,q.2]⟩
  have nn : Continuous neg := continuous_subtype_val.neg.subtype_mk _
  have bounds (x y : I) : ‖R x-R y‖≤dist x y := by
    simpa [Subtype.dist_eq,Real.dist_eq] using root_parameters_lipschitz J (spec x).1 (spec y).1 (spec x).2.1 (spec y).2.1
  have l : LipschitzWith 1 R := LipschitzWith.of_dist_le_mul (fun x y=>by
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using bounds x y)
  let F := fun x : I=>reverseSeed (R x)
  have lf : LipschitzWith 750 F := LipschitzWith.of_dist_le_mul (fun x y=>by
    change ‖reverseSeed (R x)-reverseSeed (R y)‖≤(750:ℝ)*dist x y
    exact (reverse_distance J (spec x).1 (spec y).1).trans (mul_le_mul_of_nonneg_left (bounds x y) (by norm_num)))
  let S: Set I:={x|F x=R (neg x)}
  have closed : IsClosed S:=isClosed_eq lf.continuous (l.continuous.comp nn)
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have inBall : F x∈ball center radius := by
      rw [show F x=R (neg x) from hx]
      exact roots_interior C J (ang _) (spec _).1 (spec _).2.1
    have n:=lf.continuous.continuousAt (isOpen_ball.mem_nhds inBall)
    filter_upwards [n] with y hy
    exact (spec (neg y)).2.2 _ (Metric.ball_subset_closedBall hy) (reverse_return (spec y).2.1)
  let zero : I := ⟨0,by constructor <;> norm_num [radius]⟩
  have ez : F zero=R (neg zero) := (spec _).2.2 _
    (reverseSeed_mem C J (spec zero).1 (spec zero).2.1) (reverse_return (spec zero).2.1)
  have all := (show IsClopen S from ⟨closed,op⟩).eq_univ ⟨zero,ez⟩
  let x : I:=⟨θ,abs_le.mp angle⟩
  have h : x∈S := all.symm ▸ mem_univ x
  rw [(spec x).2.2 u hu hz,(spec (neg x)).2.2 v hv zv]
  exact h

#print axioms opposite_root
end ClosedSimilarity.AxisReturn.ZeroAngle
