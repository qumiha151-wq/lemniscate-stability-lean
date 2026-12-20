import SolitonClassification.Sheets.ArcReadout

/-! # Linearized reading of a scaled displacement in the slow variables -/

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

namespace Series

def readVelocity (z v : Frame) := spin (-z.2)*fderiv ℝ draw z v

variable {s : Series} {θ : ℝ} {a b d e β : ℕ → ℝ} {z w : Frame}

theorem observe_gap (i : 0<z.1.2) (p : Tendsto β atTop (𝓝 z.2))
    (h : Tendsto (s.atFrame a d) atTop (𝓝 z)) (j : Tendsto (s.atFrame b e) atTop (𝓝 z))
    (q : Tendsto (fun n => s.H n • (s.atFrame b e n-s.atFrame a d n)) atTop (𝓝 w)) :
    Tendsto (s.initialGap b e β (s.anchor a d)) atTop (𝓝 (readVelocity z w)) := by
  have x := secant ((draw_smooth i).hasStrictFDerivAt (by simp)) j h q
  apply ((s.align_limit p).mul x).congr
  intro n
  rw [initialGap,anchor,anchor,mul_smul_comm]

theorem Located.half_step (h : s.Located θ a d β z) :
    Tendsto (fun n => s.H n • (s.atFrame a (s.phaseShift d span) n-s.atFrame a d n))
      atTop (𝓝 (halfVelocity z)) := by
  obtain ⟨J,p⟩ := window_exists h.live θ span
  have r := Prepared.half_pulse h.zero h.live p s.high s.limit
  apply (r.step h.state).congr'
  filter_upwards [s.realize p h.sample h.state] with n j
  exact congrArg (fun y => s.H n • (y-s.atFrame a d n)) j

theorem Located.velocity (h : s.Located θ a d β z) :
    readVelocity z (halfVelocity z)=↑(factor z*(span*γ)) :=
  tendsto_nhds_unique (observe_gap h.live h.aligned h.state
    (short_stays h.sample h.state h.live span) h.half_step) h.half_gap

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.observe_gap
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.velocity
