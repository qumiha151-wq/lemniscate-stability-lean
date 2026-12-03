import SolitonClassification.ZeroAngleRegular

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold (basis matrixOp)
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false

def endState (u : Triple) : State := rotatingTrajectory (seed u) (u 2)
def endDiff (u : Triple) : Triple →L[ℝ] State :=
  (supportFlowDifferential 1 (by norm_num) (inputMap u)).comp inputMap

theorem endState_derivative (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} (hu : u∈closedBall center radius) : HasStrictFDerivAt endState (endDiff u) u := by
  have ht := positive_time hu
  obtain ⟨U,R,tU,r,H⟩ := extended_tube_of_margin ht (by norm_num : (0:ℝ)<1/100)
    (fun _ h=> track_tube J hu h)
  have hp : inputMap u ∈ Ioo 0 U ×ˢ Metric.ball (seed u) (R/4) := by
    refine ⟨⟨ht,tU⟩,?_⟩
    change seedMap u∈Metric.ball (seed u) (R/4)
    rw [seedMap_apply];exact mem_ball_self (by positivity)
  have d := supportFlow_hasStrictFDerivAt_joint 1 (by norm_num) U r H hp
  convert! d.comp u inputMap.hasStrictFDerivAt using 1
  funext v
  simp [endState,inputMap,seedMap_apply,rotatingTrajectory]

theorem endDiff_apply (u w : Triple) : endDiff u w=
    w 2 • clippedField (endState u)+column u w (u 2) := by
  simp [endDiff,endState,supportFlowDifferential,inputMap,seedMap_apply,signedClippedField,
    rotatingTrajectory,column]

private theorem norm_from_columns (L : Triple →L[ℝ] State) (col : ∀j,‖L (basis j)‖≤250) :
    ‖L‖≤750 := by
  apply L.opNorm_le_bound (by norm_num)
  intro x
  have repl : x=x 0 • basis 0+x 1 • basis 1+x 2 • basis 2 := by
    ext k;fin_cases k <;> simp [basis]
  have each (j : Fin 3) : ‖x j • L (basis j)‖≤250*‖x‖ := by
    rw [norm_smul,mul_comm]
    exact mul_le_mul (col j) (norm_le_pi_norm x j) (norm_nonneg _) (by norm_num)
  calc ‖L x‖=‖x 0 • L (basis 0)+x 1 • L (basis 1)+x 2 • L (basis 2)‖ := by
         conv_lhs => rw [repl,map_add,map_add,map_smul,map_smul,map_smul]
       _ ≤ (‖x 0 • L (basis 0)‖+‖x 1 • L (basis 1)‖)+‖x 2 • L (basis 2)‖ :=
         (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
       _ ≤ _ := by linarith [each 0,each 1,each 2]

theorem endDiff_bound (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} (hu : u∈closedBall center radius) : ‖endDiff u‖≤750 := by
  obtain ⟨ht,hb,_⟩ := residual_time hu
  have e1 := J.first.variable_last last_state_small last_d_small ht hb (initial_wide hu) initial_d
  have e2 := J.second.variable_last last_state_small last_k_small ht hb (initial_wide hu) initial_k
  have time : fixedDuration+(u 2-fixedDuration)=u 2 := by ring
  rw [time,last_d] at e1;rw [time,last_k] at e2
  have x : ‖column u (basis 0) (u 2)‖≤250 := columnSmall_sound e1 (by decide +kernel)
  have y : ‖column u (basis 1) (u 2)‖≤250 := columnSmall_sound e2 (by decide +kernel)
  have c : seedMap (basis 2)=0 := by ext i;fin_cases i <;> simp [seedMap,basis]
  have w : column u (basis 2) (u 2)=0 := by simp [column,c]
  apply norm_from_columns
  intro i;rw [endDiff_apply];fin_cases i
  · simpa [basis] using x
  · simpa [basis] using y
  · change ‖basis 2 2 • clippedField (endState u)+column u (basis 2) (u 2)‖≤250
    rw [w]
    simpa [basis] using (clippedField_bound (endState u)).trans (by norm_num : (75:ℝ)≤250)

theorem endState_distance (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u v : Triple} (hu : u∈closedBall center radius) (hv : v∈closedBall center radius) :
    ‖endState u-endState v‖≤750*‖u-v‖ :=
  (convex_closedBall center radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun _ h => (endState_derivative J h).hasFDerivAt.hasFDerivWithinAt) (fun _ h=>endDiff_bound J h) hv hu

#print axioms endState_distance
end ClosedSimilarity.AxisReturn.ZeroAngle
