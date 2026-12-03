import SolitonClassification.ZeroAngleTangentMap

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold (basis)
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false

private theorem jac_entries {u : Triple} (hu : u∈closedBall center radius) (i j : Fin 3) :
    |shotJacobian u (basis j) i-(refQ i j:ℝ)|≤(errQ i j:ℝ) := by
  have tube : rotatingTrajectory (seed u) (u 2)∈outerTube :=
    outerTube_of_margin (track_tube wide_track hu (t:=u 2) ⟨(positive_time hu).le,le_rfl⟩) (by simp)
  obtain ⟨ht,hb,_⟩:=residual_time hu
  have e0:=state_variable_last wide_track.state last_state_small ht hb (initial_wide hu)
  have e1:=wide_track.first.variable_last last_state_small last_d_small ht hb (initial_wide hu) initial_d
  have e2:=wide_track.second.variable_last last_state_small last_k_small ht hb (initial_wide hu) initial_k
  have ti : fixedDuration+(u 2-fixedDuration)=u 2 := by ring
  rw [ti,last_state] at e0
  rw [ti,last_d] at e1
  rw [ti,last_k] at e2
  rw [jacobian_eq_endpointColumn u (basis j) tube]
  exact MatrixCertificate.near_sound (MatrixCertificate.jacBall_sound u e0 e1 e2 i j) (concrete_entries i j)

theorem tangent_two_coordinates {v : Triple} (h : HasDerivAt realBranch v 0) :
    v=v 0 • basis 0+v 1 • basis 1 := by
  have zero : v 2=0 := (hasDerivAt_pi.mp h 2).unique zero_length_derivative
  ext i;fin_cases i <;> simp [basis,zero]

private theorem support_fraction {a b g h d k x y : ℝ}
    (ha : a∈Icc 3.99 4.27) (hb : b∈Icc 4.24 4.70) (hg : g∈Icc 2.08 2.12)
    (hh : h∈Icc 6.05 6.14) (hd : d∈Icc 0.991 0.997) (hk : k∈Icc 0.469 0.475)
    (lin0 : a*x+b*y=0) (lin2 : -(g*x+h*y)=1) :
    1/3<d*x-k*y ∧ d*x-k*y<1/2 := by
  let D:=a*h-b*g
  have ah := mul_le_mul ha.1 hh.1 (by norm_num) (by linarith [ha.1])
  have bg := mul_le_mul hb.2 hg.2 (by linarith [hg.1]) (by norm_num)
  have ah' := mul_le_mul ha.2 hh.2 (by linarith [hh.1]) (by norm_num)
  have bg' := mul_le_mul hb.1 hg.1 (by norm_num) (by linarith [hb.1])
  have r : 14<D ∧ D<18 := by dsimp [D];constructor <;> linarith
  have nx : D*x=b := by dsimp [D];linear_combination h*lin0+b*lin2
  have ny : D*y= -a := by dsimp [D];linear_combination -g*lin0-a*lin2
  have den : (d*x-k*y)*D=d*b+k*a := by linear_combination d*nx-k*ny
  have db := mul_le_mul hd.1 hb.1 (by norm_num) (by linarith [hd.1])
  have ka := mul_le_mul hk.1 ha.1 (by norm_num) (by linarith [hk.1])
  have db' := mul_le_mul hd.2 hb.2 (by linarith [hb.1]) (by norm_num)
  have ka' := mul_le_mul hk.2 ha.2 (by linarith [ha.1]) (by norm_num)
  have pos : 0<D := by linarith [r.1]
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith [r.2] : 1/3*D<(d*x-k*y)*D) pos.le
  · exact lt_of_mul_lt_mul_right (by linarith [r.1] : (d*x-k*y)*D<1/2*D) pos.le

theorem support_direction_bounds {v : Triple} (dv : HasDerivAt realBranch v 0)
    (rhs : shotJacobian (realBranch 0) v=basis 2)
    {d k : ℝ} (hd : |d-0.994|≤0.003) (hk : |k+0.472|≤0.003) :
    1/3<d*v 0+k*v 1 ∧ d*v 0+k*v 1<1/2 := by
  let u:=realBranch 0
  let j:=fun (i l : Fin 3)=>shotJacobian u (basis l) i
  have hu : u∈closedBall center radius := (branch_spec (clipAngle 0)).1
  have a:=abs_le.mp (jac_entries hu 0 0)
  have b:=abs_le.mp (jac_entries hu 0 1)
  have g:=abs_le.mp (jac_entries hu 2 0)
  have h:=abs_le.mp (jac_entries hu 2 1)
  norm_num [refQ,errQ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at a b g h
  have rep:=tangent_two_coordinates dv
  have lin:=rhs
  conv_lhs at lin => rw [rep,map_add,map_smul,map_smul]
  have l0:=congrFun lin 0
  have l2:=congrFun lin 2
  change v 0*j 0 0+v 1*j 0 1=0 at l0
  change v 0*j 2 0+v 1*j 2 1=1 at l2
  have D:=abs_le.mp hd
  have K:=abs_le.mp hk
  have z:=support_fraction (a:=j 0 0) (b:=j 0 1) (g:= -j 2 0) (h:= -j 2 1) (d:=d) (k:= -k) (x:=v 0) (y:=v 1)
    (by dsimp [j];constructor <;> linarith) (by dsimp [j];constructor <;> linarith)
    (by dsimp [j];constructor <;> linarith) (by dsimp [j];constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith) (by linarith) (by linarith)
  simpa only [neg_mul,sub_neg_eq_add] using z

#print axioms support_direction_bounds
end ClosedSimilarity.AxisReturn.ZeroAngle
