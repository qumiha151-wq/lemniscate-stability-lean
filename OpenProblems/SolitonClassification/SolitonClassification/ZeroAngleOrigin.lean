import SolitonClassification.ZeroAngleEndpoint
import SolitonClassification.ZeroAngleConcentration
import SolitonClassification.ZeroAngleReflection

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false

theorem reverseSeed_mem
    (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) :
    reverseSeed u∈closedBall center radius := by
  have near := zero_root_near_center C J hu hz
  have c0 : center∈closedBall center radius := Metric.mem_closedBall_self (by norm_num [radius])
  have dist := endState_distance J hu c0
  have h : ‖endState u-endState center‖≤750/10^9 := by linarith
  have e0 := (norm_le_pi_norm (endState u-endState center) 0).trans h
  have e2 := (norm_le_pi_norm (endState u-endState center) 2).trans h
  change |endState u 0-endState center 0|≤750/10^9 at e0
  change |endState u 2-endState center 2|≤750/10^9 at e2
  have hc := C.endpoint _ initial_center
  have x := hc 0;have p := hc 2
  change (boxFn centerEnd 0).Contains mesh (endState center 0) at x
  change (boxFn centerEnd 2).Contains mesh (endState center 2) at p
  norm_num [boxFn,centerEnd,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at x p
  rw [Metric.mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by norm_num [radius] : (0:ℝ)≤radius)).mpr
  intro i
  fin_cases i
  · change |endState u 2-1.6548754598234365|≤radius
    rw [abs_le];have r:=abs_le.mp e2;norm_num [radius];constructor <;> linarith
  · change |-(endState u 0)-1.8128252384140608|≤radius
    rw [abs_le];have r:=abs_le.mp e0;norm_num [radius];constructor <;> linarith
  · change ‖(u-center) 2‖≤radius
    exact (norm_le_pi_norm (u-center) 2).trans (by simpa [Metric.mem_closedBall,dist_eq_norm] using hu)

theorem root_through_origin
    (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) :
    rotatingX (seed u) (u 2/2)=0 ∧ rotatingY (seed u) (u 2/2)=0 := by
  obtain ⟨v,_,_,uniq⟩ := of_two_tracks C J 0 (by norm_num [radius])
  have e : reverseSeed u=u := (uniq _ (reverseSeed_mem C J hu hz) (reverse_zero hz)).trans (uniq _ hu hz).symm
  exact through_origin_of_reversal hz e

#print axioms root_through_origin
end ClosedSimilarity.AxisReturn.ZeroAngle
