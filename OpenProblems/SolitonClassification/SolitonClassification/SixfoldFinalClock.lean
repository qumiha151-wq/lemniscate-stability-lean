import SolitonClassification.SixfoldTapeBounds
import SolitonClassification.SixfoldFinalVariationBoxes
import SolitonClassification.SixfoldBroadStep
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.UniversalMajorant
open SolitonClassification.Reflected (mesh)
set_option backward.isDefEq.respectTransparency false

theorem final_time_bounds {u : Triple} (hu : u∈box) :
    let t := u 2-335*(broadStep:ℝ);
    t∈Icc 0 (universalStepCap:ℝ) ∧ finalTime.Contains mesh t := by
  have hr : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
  have b := (norm_le_pi_norm (u-center) 2).trans hr
  change |u 2-center 2|≤radius at b
  have bh := abs_le.mp b
  rw [show center 2=2.5176639590121384 by rfl] at bh
  norm_num [radius] at bh
  dsimp only
  norm_num [broadStep,universalStepCap,finalTime,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le,Set.mem_Icc]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩


#print axioms final_time_bounds
end ClosedSimilarity.AxisReturn.Sixfold.Tape
