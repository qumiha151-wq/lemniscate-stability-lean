import SolitonClassification.Sheets.ZeroPhase

/-! # Compute the frozen integral component by component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
theorem frozen_pair {V W E F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (b : Sampler V E) (g : Sampler W F) (z : V × W) (s : ℝ) :
    frozen (b.pair g) z s=(frozen b z.1 s,frozen g z.2 s) := by
  have d (t : ℝ) : HasDerivAt
      (fun r => frozen (b.pair g) z r-(frozen b z.1 r,frozen g z.2 r)) 0 t := by
    apply ((frozen_d (b.pair g) z t).sub
      ((frozen_d b z.1 t).prodMk (frozen_d g z.2 t))).congr_deriv
    exact sub_self _
  have k := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) s 0
  apply sub_eq_zero.mp
  simpa only [frozen,intervalIntegral.integral_same,show ((0:E),(0:F))=(0:E × F) from rfl,
    sub_self] using k

theorem component_avg (θ : ℝ) (y : Bands) :
    frozen (probe θ span) y 1=
      (((halfMean θ y.1.1.1,halfMean θ y.1.1.2),halfMean θ y.1.2),halfMean θ y.2) := by
  rw [probe,read4,frozen_pair,frozen_pair,frozen_pair]
  rfl
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.component_avg
