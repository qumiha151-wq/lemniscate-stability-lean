import SolitonClassification.Sheets.MovingReading

/-! # First variation of the actual projected speed, including moving phase points -/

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
variable {ι : Type} {l : Filter ι} {t c : ι → ℝ} {x : ι → Frame}
    {θ s : ℝ} {z : Frame}
    (u : Tendsto t l (𝓝 s)) (h : Tendsto c l atTop)
    (e : Tendsto x l (𝓝 z))
    (j : Tendsto (fun n => c n • (x n-z)) l (𝓝 (modelWave θ z s)))

include u h e j

theorem speed_response (i : 0<z.1.2) :
    Tendsto (fun n => c n*(velocityAt z θ (t n) (c n)⁻¹ (x n)-velocityAt z θ (t n) 0 z))
      l (𝓝 (speedCorrection θ z s)) := by
  have k := secant ((speed_smooth i (readCos θ s) (readV θ s)).hasStrictFDerivAt (by simp))
    (pulse_read θ h.inv_tendsto_atTop u e)
    (pulse_read θ (r:=fun _ => 0) tendsto_const_nhds u (x:=fun _ => z) tendsto_const_nhds)
    (pulse_scaled u h e j)
  rw [speed_diff i] at k
  exact k

theorem speed_difference {y : ι → Frame} (i : 0<z.1.2) (a : Tendsto y l (𝓝 z))
    (b : Tendsto (fun n => c n • (y n-z)) l (𝓝 (modelWave (θ+span) z s))) :
    Tendsto (fun n => c n*(velocityAt z θ (t n) (c n)⁻¹ (x n)-
      velocityAt z (θ+span) (t n) (c n)⁻¹ (y n))) l
        (𝓝 (speedCorrection θ z s-speedCorrection (θ+span) z s)) := by
  apply ((speed_response u h e j i).sub (speed_response u h a b i)).congr
  intro n
  rw [zero_velocity z θ (t n),←mul_sub,sub_sub_sub_cancel_right]
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.speed_difference
