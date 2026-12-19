import SolitonClassification.Limits.UniformParameter

/-! # Smooth observables at a pair of arbitrary phases -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Family
variable {q : ℝ} (f : Family q)

def outputs (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (√2*cycle*avg (slowTime (f.wave p.1))/p.2.1,
   √2*cycle*avg (spinRate (f.wave p.1))/p.2.1^2,
   (p.2.1/p.2.2)^2,p.2.1)

theorem outputs_zero : f.outputs (0,1,1)=(√2*cycle,√2*cycle*(-q/3),1,1) := by
  simp [outputs,f.at_zero,avg_time,avg_spin]

theorem outputs_diff : DifferentiableAt ℝ f.outputs (0,1,1) := by
  have := time_cd.differentiable (by norm_num)
  have := spin_cd.differentiable (by norm_num)
  have := f.analytic_wave.differentiableAt
  unfold outputs
  fun_prop (disch := norm_num)

end Family

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Family.outputs_zero
#print axioms ClosedSimilarity.Limits.Branch.Family.outputs_diff
