import CentroidEscape.ShortTime
import CentroidEscape.ShortProbe

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def fluxQ (q : Node) : RationalVector3 :=
  let z := fun i => (q i:ℚ)/S
  ![4*z 3,4*(-16*z 4*z 3),64*(-32*(z 4)^3+(z 0*z 3-z 1*z 2)/16)]

theorem flux_cast (q : Node) :
    castRationalVector3 (fluxQ q) = shootingProjection (weightedField (nodeValue q)) := by
  ext i
  fin_cases i <;> simp [fluxQ,castRationalVector3,nodeValue,shootingProjection,weightedField]

theorem flux_close :
    ‖col 2-shootingProjection (weightedField (nodeValue Center.v24))‖ ≤ (1:ℝ)/1000 := by
  let w : RationalVector3 := fun i => J i 2
  have c : checkRationalVectorBound (w-fluxQ Center.v24) (1/1000) = true := by decide +kernel
  have e := checkRationalVectorBound_sound c
  have a : castRationalVector3 (w-fluxQ Center.v24)=col 2-castRationalVector3 (fluxQ Center.v24) := by
    ext i
    simp [castRationalVector3,w,col]
  rw [a,flux_cast] at e
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using e

theorem node_in : nodeValue Center.v24 ∈ weightedTube := by
  intro i h
  fin_cases i <;> norm_num [nodeValue,Center.v24,S,tubeRadius] at *
  exact h rfl

theorem last_column : ‖W seed T-col 2‖ ≤ (1:ℝ)/500 := by
  have w := clippedField_lipschitz.norm_sub_le (trace seed T) (nodeValue Center.v24)
  rw [clippedField_eq node_in] at w
  have q := shootingProjection_lipschitz.norm_sub_le (clippedField (trace seed T))
    (weightedField (nodeValue Center.v24))
  norm_num only [NNReal.coe_ofNat] at q w
  have k := norm_sub_le_norm_sub_add_norm_sub (W seed T)
    (shootingProjection (weightedField (nodeValue Center.v24))) (col 2)
  rw [norm_sub_rev _ (col 2)] at k
  rw [norm_sub_rev]
  unfold W at k ⊢
  rw [norm_sub_rev _ (col 2)] at k
  linarith only [center_result.2,w,q,k,flux_close]

theorem last_probe : ‖F (near 2)-F seed-δ • col 2‖ ≤ δ/400 := by
  have hinit : shootingInitial (near 2) = shootingInitial seed := by
    ext i
    fin_cases i <;> simp [shootingInitial,near,unit]
  have ht : (near 2) 2 = T+δ := by simp [near,unit,seed]
  have val : F (near 2) = G seed (T+δ) := by
    rw [F,actualShootingMap,ht,hinit]
    rfl
  have hs : T+δ ∈ Icc 0 U := ⟨add_nonneg t_pos.le delta_pos.le, by unfold U δ; linarith⟩
  have e := time_remainder seed (t:=T) ⟨t_pos.le,t_sub⟩ hs
  rw [add_sub_cancel_left] at e
  rw [val,show F seed=G seed T by rfl]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (δ • W seed T) _).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos delta_pos]
  unfold δ at e ⊢
  linarith only [e,last_column]

end CentroidEscape.Short
#print axioms CentroidEscape.Short.last_column
#print axioms CentroidEscape.Short.last_probe
