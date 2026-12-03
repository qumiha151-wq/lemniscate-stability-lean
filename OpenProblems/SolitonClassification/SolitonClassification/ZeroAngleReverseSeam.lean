import SolitonClassification.ZeroAngleReflection

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set SolitonClassification.Rotating
set_option backward.isDefEq.respectTransparency false

private theorem add_initial_angle (a : State) (θ s : ℝ) :
    rotatingTrajectory (a+angleVector θ) s=rotatingTrajectory a s+angleVector θ := by
  have e:= supportFlow_unique 1 (by norm_num) (x:=fun t=>rotatingTrajectory a t+angleVector θ) (a:=a+angleVector θ)
    (by rw [rotatingTrajectory_zero]) (fun t=>by
      rw [signedClippedField,one_smul,clippedField_angle_invariant]
      exact (rotatingTrajectory_derivative a t).add_const _)
  exact (congrFun e s).symm

theorem reverse_return_trajectory {u : Triple} {θ : ℝ} (hz : residual θ u=0) (s : ℝ) :
    rotatingTrajectory (seed (reverseSeed u)) s=
      reverseState (rotatingTrajectory (seed u) (u 2-s))+angleVector (-θ) := by
  let z:=rotatingTrajectory (seed u) (u 2)
  have h1 : 8*z 1=0 := congrFun hz 0
  have h3 : z 3=0 := congrFun hz 1
  have h5 : z 5=θ := sub_eq_zero.mp (congrFun hz 2)
  have h4 : z 4=0 := rotatingTrajectory_parameter_constant (seed u) (u 2)
  have e : z 1=0 := by linarith
  have init : seed (reverseSeed u)=reverseState z+angleVector (-θ) := by
    change ![-z 0,0,-z 2,0,0,0]=_
    ext i;fin_cases i <;> simp [reverseState,angleVector,h3,h4,h5,e]
  rw [init,add_initial_angle];exact congrArg (·+angleVector (-θ)) (reverse_trajectory (seed u) (u 2) s)

theorem reverse_return {u : Triple} {θ : ℝ} (hz : residual θ u=0) : residual (-θ) (reverseSeed u)=0 := by
  have e:=reverse_return_trajectory hz (u 2)
  rw [sub_self,rotatingTrajectory_zero] at e
  ext i;fin_cases i
  · change 8*rotatingTrajectory (seed (reverseSeed u)) (u 2) 1=0;rw [e];simp [reverseState,seed,start,angleVector]
  · change rotatingTrajectory (seed (reverseSeed u)) (u 2) 3=0;rw [e];simp [reverseState,seed,start,angleVector]
  · change rotatingTrajectory (seed (reverseSeed u)) (u 2) 5-(-θ)=0;rw [e];simp [reverseState,seed,start,angleVector]

#print axioms reverse_return
end ClosedSimilarity.AxisReturn.ZeroAngle
