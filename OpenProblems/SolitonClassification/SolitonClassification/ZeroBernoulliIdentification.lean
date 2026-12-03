import SolitonClassification.ZeroBernoulliModel
import SolitonClassification.ZeroAngleEndpoint

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
open Real Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private theorem candidate_near {L ε : ℝ} (he : 1/10^12≤ε) (ht : |L-center 2|≤ε) :
    ‖parameters L-center‖≤ε := by
  have h := d_interval
  have hk : 1.81282523841405<3/d ∧ 3/d<1.81282523841408 := by
    rw [lt_div_iff₀ d_pos,div_lt_iff₀ d_pos]
    constructor <;> linarith [h.1,h.2]
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0≤ε)).mpr
  intro i;fin_cases i
  · change |d-1.6548754598234365|≤ε;rw [abs_le];constructor <;> linarith [h.1,h.2]
  · change |3/d-1.8128252384140608|≤ε;rw [abs_le];constructor <;> linarith [hk.1,hk.2]
  · exact ht

private theorem time_mem {L : ℝ} (h : |L-center 2|≤radius) :
    parameters L∈closedBall center radius := by
  simpa [Metric.mem_closedBall,dist_eq_norm] using candidate_near (by norm_num [radius]) h

private theorem candidate_small_slope
    (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration) :
    |v (center 2)|≤1/10^7 := by
  have e := C.endpoint _ initial_center 1
  change (boxFn centerEnd 1).Contains mesh (endState center 1) at e
  norm_num [boxFn,centerEnd,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at e
  have zero : |center 2-center 2|≤radius := by norm_num [radius]
  have ne : ‖parameters (center 2)-center‖≤1/10^12 :=
    candidate_near le_rfl (by norm_num)
  have c0 : center∈closedBall center radius := mem_closedBall_self (by norm_num [radius])
  have dist:=endState_distance J (time_mem zero) c0
  have lim:‖endState (parameters (center 2))-endState center‖≤750/10^12 := by linarith
  have vel:= (norm_le_pi_norm (endState (parameters (center 2))-endState center) 1).trans lim
  change |rotatingTrajectory (seed (parameters (center 2))) (center 2) 1-endState center 1|≤_ at vel
  rw [trajectory] at vel
  change |v (center 2)/8-endState center 1|≤_ at vel
  rw [abs_le] at vel ⊢
  constructor <;> linarith [vel.1,vel.2,e.1,e.2]

private theorem candidate_acceleration
    (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {L : ℝ} (h : |L-center 2|≤radius) : 1≤deriv v L := by
  have e := C.endpoint _ initial_center 0
  change (boxFn centerEnd 0).Contains mesh (endState center 0) at e
  norm_num [boxFn,centerEnd,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at e
  have near := candidate_near (by norm_num [radius] : (1:ℝ)/10^12≤radius) h
  have dist:=endState_distance J (time_mem h) (Metric.mem_closedBall_self (by norm_num [radius]))
  have sq : ‖endState (parameters L)-endState center‖≤750*radius := by linarith
  have pos:=(norm_le_pi_norm (endState (parameters L)-endState center) 0).trans sq
  change |rotatingTrajectory (seed (parameters L)) L 0-endState center 0|≤_ at pos
  rw [trajectory] at pos
  change |k L-endState center 0|≤750*radius at pos
  rw [abs_le] at pos
  have neg : 1.75≤ -k L := by norm_num [radius] at pos;linarith [pos.2,e.2]
  have big:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.75) neg 3
  rw [(dv L).deriv];nlinarith

theorem exact_return
    (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration) :
    ∃L,parameters L∈closedBall center radius ∧ residual 0 (parameters L)=0 := by
  let low:=center 2-radius
  let high:=center 2+radius
  let times:=Icc low high
  have rad:0<radius := by norm_num [radius]
  have hl : low∈times := ⟨le_rfl,by dsimp only [low,high];linarith⟩
  have hr : high∈times := ⟨hl.2,le_rfl⟩
  have hm : center 2∈times := by dsimp only [times,low,high];exact ⟨by linarith,by linarith⟩
  have inside {L : ℝ} (hL : L∈times) : |L-center 2|≤radius := by
    change center 2-radius≤L ∧ L≤center 2+radius at hL
    rw [abs_le];constructor <;> linarith [hL.1,hL.2]
  have cont : Continuous v := continuous_iff_continuousAt.mpr (fun t=>(dv t).continuousAt)
  have inc : ∀x∈times,∀y∈times,x≤y → (1:ℝ)*(y-x)≤v y-v x := by
    apply (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
    · exact cont.continuousOn
    · exact fun t _=>(dv t).differentiableAt.differentiableWithinAt
    · exact fun _ ht=>candidate_acceleration C J (inside (interior_subset ht))
  have left:=inc low hl _ hm hm.1
  have right:=inc _ hm high hr hm.2
  have atCenter:=abs_le.mp (candidate_small_slope C J)
  have bracket : (0:ℝ)∈Icc (v low) (v high) := by
    dsimp only [low,high] at left right ⊢
    norm_num [radius] at left right ⊢
    constructor <;> linarith [atCenter.1,atCenter.2]
  obtain ⟨L,hL,stat⟩:=intermediate_value_Icc hl.2 cont.continuousOn bracket
  refine ⟨L,time_mem (inside hL),residual_zero_of_stationary L ?_⟩
  change 8*rotatingTrajectory (seed (parameters L)) L 1=0
  rw [trajectory];change 8*(v L/8)=0;rw [stat];ring

theorem exact_zero_parameters
    (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) :
    u=parameters (u 2) := by
  obtain ⟨L,hL,stat⟩:=exact_return C J
  obtain ⟨_,_,_,uniq⟩:=of_two_tracks C J 0 (by norm_num [radius])
  have same: u=parameters L := (uniq _ hu hz).trans (uniq _ hL stat).symm
  rw [same];rfl

#print axioms exact_zero_parameters
end ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
