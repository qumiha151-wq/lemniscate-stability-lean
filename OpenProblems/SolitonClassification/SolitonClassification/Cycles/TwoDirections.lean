import SolitonClassification.Cycles.LinearVariation

/-! # The elapsed-time and initial-phase columns of the return derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

theorem clock_d (s : ℝ) : HasDerivAt center (axisH 1) s :=
  ((hasDerivAt_id' s).prodMk (hasDerivAt_const s 0)).prodMk (hasDerivAt_const s (0,0))

variable {F : MapFamily} {σ t : ℝ} {k : ℕ} (h : Sign σ) (i : 0<t)
    (v : ReturnsAt F (launch σ t k))
include h i v

theorem column_time :
    differential F (launch σ t k) (axisH 1,0)=axisX (spike t) := by
  let H := elapsedAt (2*k) t
  have y : ellipsePoint σ t 1 H=start σ t 1 := by
    simpa only [zero_add,point_zero _ _ i] using (point_return σ 1 i k 0)
  exact variation v rfl ((clock_d H).prodMk (hasDerivAt_const H (start σ t 1)))
    (moving_axis h i y) (time_rule h i v)

theorem column_phase (j : t≠1) (x : ℝ) :
    differential F (launch σ t k) (0,axisX x)=axisX x := by
  have a : phaseData σ t k 0=launch σ t k := by
    rw [phaseData,point_zero _ _ i,launch]
  have b := moving_axis h i (point_zero σ 1 i)
  have e : differential F (launch σ t k) (0,axisX (spike t))=axisX (spike t) :=
    variation v a ((hasDerivAt_const _ _).prodMk b) b (shift_rule h i v)
  have r : (x/spike t) • axisX (spike t)=axisX x := by
    simp [axisX,div_mul_cancel₀ _ (spike_ne i j)]
  have l := congrArg (fun y : Body => (x/spike t) • y) e
  simpa only [←map_smul,Prod.smul_mk,smul_zero,r] using! l

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.column_time
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.column_phase
