import SolitonClassification.ZeroAngleTangentBounds
import SolitonClassification.ZeroAngleMidpointColumns

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating
open Sixfold (basis)
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def centerTime : ℝ := realBranch 0 2/2
def shotState (p : ℝ×ℝ) : State := rotatingTrajectory (seed (realBranch p.1)) p.2

theorem bernoulli_midpoint_support :
    shotState (0,centerTime) 2=0 ∧ shotState (0,centerTime) 3=0 := by
  let u:=realBranch 0
  have zero : (clipAngle 0).val=0 := by norm_num [clipAngle,radius]
  have hz : residual 0 u=0 := zero ▸ (branch_spec (clipAngle 0)).2.1
  have rev : reverseSeed u=u := by
    apply (branch_reverses (clipAngle 0)).trans
    apply congrArg branch
    exact Subtype.ext (by simp [oppositeAngle,zero])
  have eq:=reverse_at_zero hz centerTime
  rw [rev,show u 2-centerTime=centerTime by change u 2-u 2/2=u 2/2;ring] at eq
  have p : shotState (0,centerTime) 2= -shotState (0,centerTime) 2 := congrFun eq 2
  have q : shotState (0,centerTime) 3= -shotState (0,centerTime) 3 := congrFun eq 3
  exact ⟨by linarith,by linarith⟩

def shotStateDiff (v : Triple) : (ℝ×ℝ) →L[ℝ] State :=
  (supportFlowDifferential 1 (by norm_num) (centerTime,seed (realBranch 0))).comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (seedMap.comp
      ((ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))))

theorem shotState_hasStrictFDeriv {v : Triple} (d : HasStrictDerivAt realBranch v 0) :
    HasStrictFDerivAt shotState (shotStateDiff v) (0,centerTime) := by
  let u:=realBranch 0
  have hu : u∈closedBall center radius := (branch_spec (clipAngle 0)).1
  have t := positive_time hu
  obtain ⟨U,R,hU,hR,H⟩:=extended_tube_of_margin t (by norm_num:(0:ℝ)<1/100)
    (fun s hs=>track_tube wide_track hu hs)
  have hi : (centerTime,seed u)∈Ioo 0 U ×ˢ ball (seed u) (R/4) := by
    change (0<u 2/2 ∧ u 2/2<U) ∧ _
    exact ⟨⟨by linarith,by linarith⟩,mem_ball_self (by positivity)⟩
  have f:=supportFlow_hasStrictFDerivAt_joint 1 (by norm_num) U hR H hi
  have fstD : HasStrictFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (0,centerTime) := hasStrictFDerivAt_fst
  have sndD : HasStrictFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,centerTime) := hasStrictFDerivAt_snd
  have s:=seedMap.hasStrictFDerivAt.comp (0,centerTime) (d.hasStrictFDerivAt.comp (0,centerTime) fstD)
  have paired:=sndD.prodMk s
  have P : HasStrictFDerivAt (fun p : ℝ×ℝ=>(p.2,seed (realBranch p.1)))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (seedMap.comp
      ((ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))) (0,centerTime) := by
    simpa only [Function.comp_apply,seedMap_apply] using! paired
  exact f.comp ((0:ℝ),centerTime) P

theorem shotStateDiff_apply (v : Triple) (a b : ℝ) :
    shotStateDiff v (a,b)= b • field (shotState (0,centerTime))+
      a • column (realBranch 0) v centerTime := by
  have hu := (branch_spec (clipAngle 0)).1
  have ht:=positive_time hu
  have mem : centerTime∈Icc 0 (realBranch 0 2) := by
    change (0≤branch (clipAngle 0) 2/2 ∧ branch (clipAngle 0) 2/2≤branch (clipAngle 0) 2)
    constructor <;> linarith
  have tube : shotState (0,centerTime)∈outerTube :=
    outerTube_of_margin (track_tube wide_track hu mem) (by simp [shotState,realBranch])
  simp [shotStateDiff,supportFlowDifferential,signedClippedField,column,shotState,rotatingTrajectory] at *
  rw [clippedField_eq tube]

theorem transverse_components {v : Triple} (dv : HasDerivAt realBranch v 0)
    (rhs : shotJacobian (realBranch 0) v=basis 2) :
    let c:=column (realBranch 0) v centerTime 2
    1/3<c ∧ c<1/2 ∧ ∀a b:ℝ,
      shotStateDiff v (a,b) 2=a*c ∧ shotStateDiff v (a,b) 3=b+a*column (realBranch 0) v centerTime 3 := by
  dsimp only
  let u:=realBranch 0
  have h:=midpoint_column_bounds (branch_spec (clipAngle 0)).1
  have b:=support_direction_bounds dv rhs h.1 h.2
  have rep:=tangent_two_coordinates dv
  have c : column u v centerTime 2=column u (basis 0) centerTime 2*v 0+column u (basis 1) centerTime 2*v 1 := by
    conv_lhs => rw [rep]
    simp [column,mul_comm]
  refine ⟨by change 1/3<column u v centerTime 2;rw [c];exact b.1,
    by change column u v centerTime 2<1/2;rw [c];exact b.2,?_⟩
  intro a b
  rw [shotStateDiff_apply]
  have ⟨hp,hq⟩:=bernoulli_midpoint_support
  simp [field,hp,hq]

#print axioms transverse_components
end ClosedSimilarity.AxisReturn.ZeroAngle
