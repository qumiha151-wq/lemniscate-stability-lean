import SolitonClassification.SixfoldFinalClock
import SolitonClassification.SixfoldTimeColumn
import SolitonClassification.SixfoldFinalVariationBoxes
import SolitonClassification.SixfoldColumnsB000
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set Metric SolitonClassification.Rotating
open SolitonClassification.Rotating.UniversalMajorant
open SolitonClassification.Reflected (Box BoxContains mesh boxFn Flow boxSmall)
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
theorem d_input : BoxContains SixfoldColumnsB000.d0 (seedMap (basis 0)) := by
  intro i;fin_cases i <;> norm_num [seedMap,basis,boxFn,SixfoldColumnsB000.d0,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains]

theorem d_endpoint_of_prefix (P : ColumnChain broadStep broadStart lastState SixfoldColumnsB000.d0 dPenultimate (335*(broadStep:ℝ))) {u : Triple} (hu : u∈box) : BoxContains dFinal (column u (basis 0) (u 2)) := by
  obtain ⟨ht,hb⟩ := final_time_bounds hu
  have E := P.variable_last last_start_small d_small ht hb (expanded_start hu) d_input
  change BoxContains (advanceColumnOn finalTime lastState dPenultimate) (fderiv ℝ (Flow (335*(broadStep:ℝ)+(u 2-335*(broadStep:ℝ)))) (seed u) (seedMap (basis 0))) at E
  rw [d_last_checked,show 335*(broadStep:ℝ)+(u 2-335*(broadStep:ℝ))=u 2 by ring] at E
  exact E
theorem k_input : BoxContains SixfoldColumnsB000.k0 (seedMap (basis 1)) := by
  intro i;fin_cases i <;> norm_num [seedMap,basis,boxFn,SixfoldColumnsB000.k0,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains]


theorem k_endpoint_of_prefix (P : ColumnChain broadStep broadStart lastState SixfoldColumnsB000.k0 kPenultimate (335*(broadStep:ℝ))) {u : Triple} (hu : u∈box) : BoxContains kFinal (column u (basis 1) (u 2)) := by
  obtain ⟨ht,hb⟩ := final_time_bounds hu
  have E := P.variable_last last_start_small k_small ht hb (expanded_start hu) k_input
  change BoxContains (advanceColumnOn finalTime lastState kPenultimate) (fderiv ℝ (Flow (335*(broadStep:ℝ)+(u 2-335*(broadStep:ℝ)))) (seed u) (seedMap (basis 1))) at E
  rw [k_last_checked,show 335*(broadStep:ℝ)+(u 2-335*(broadStep:ℝ))=u 2 by ring] at E
  exact E
end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.d_endpoint_of_prefix
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.k_endpoint_of_prefix
