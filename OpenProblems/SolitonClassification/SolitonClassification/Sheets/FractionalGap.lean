import SolitonClassification.Sheets.FrameReadout

/-! # The leading displacement between opposite zero sections for an arbitrary return fraction -/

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

variable {s : Series} {θ r : ℝ} {a b d e β : ℕ → ℝ} {z : Frame}

theorem projected_fraction (z : Frame) (r : ℝ)
    (v : readVelocity z (halfVelocity z)=↑(factor z*(span*γ))) :
    readVelocity z (r • tangentStep z-halfVelocity z)=↑(leadGap z r) := by
  rw [readVelocity,tangentStep,map_sub,map_smul,map_add,Complex.real_smul,mul_sub,
    mul_left_comm _ (r:ℂ),mul_add]
  unfold readVelocity at v
  rw [v,leadGap,span]
  push_cast
  ring

theorem fractional_gap (h : s.Located θ a d β z)
    (j : Tendsto (s.atFrame b e) atTop (𝓝 z))
    (q : Tendsto (fun n => s.H n • (s.atFrame b e n-s.atFrame a d n))
      atTop (𝓝 (r • tangentStep z))) :
    Tendsto (s.initialGap b e β (s.anchor a (s.phaseShift d span))) atTop
      (𝓝 (leadGap z r:ℂ)) := by
  rw [←projected_fraction z r h.velocity]
  apply observe_gap h.live h.aligned (short_stays h.sample h.state h.live span) j
  apply (q.sub h.half_step).congr
  intro n
  rw [←smul_sub,sub_sub_sub_cancel_right]

theorem pairing_of_fraction (k : Zero θ) (u : s.Sampled d θ) (w : s.Sampled e θ)
    (i : 0<z.1.2) (h : Tendsto (s.atFrame a d) atTop (𝓝 z))
    (j : Tendsto (s.atFrame b e) atTop (𝓝 z))
    (q : Tendsto (fun n => s.H n • (s.atFrame b e n-s.atFrame a d n))
      atTop (𝓝 (r • tangentStep z))) :
    s.Pairing θ a (s.phaseShift d span) b e z r := by
  have m := short_stays u h i span
  have v : Tendsto (s.axis a (s.phaseShift d span)) atTop (𝓝 z.2) := m.snd_nhds
  exact ⟨⟨k.next,s.launch_change u span,m,i,v⟩,⟨k,w,j,i,v⟩,
    fractional_gap ⟨k,u,h,i,v⟩ j q⟩

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.projected_fraction
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.pairing_of_fraction
