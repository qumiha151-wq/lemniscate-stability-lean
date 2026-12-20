import SolitonClassification.Sheets.WeightLimit

/-! # Two coordinate speeds of a magnified arc with a fixed reference point -/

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

open LocalArc
def lane (s : Series) (θ : ℝ) (a d β : ℕ → ℝ) (o : ℕ → ℂ) (n : ℕ) :=
  planeTrack (atPhase vW θ) (zoom (s.g n) (a n) (d n) (β n) (o n))

def offset (s : Series) (a d β : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  (s.seen a d n t).2-β n

variable {s : Series} {θ : ℝ} {a d β : ℕ → ℝ} {o : ℕ → ℂ} {z : Frame}

theorem lane_d (k : Zero θ) {n : ℕ} (v : At (s.p n) (d n) θ) (t : ℝ) :
    HasDerivAt (s.lane θ a d β o n).X
        (s.speedAt d n t*alongSpeed (atPhase vW θ) (s.offset a d β n t) t) t ∧
    HasDerivAt (s.lane θ a d β o n).Y
        (s.speedAt d n t*acrossSpeed (atPhase vW θ) (s.offset a d β n t) t) t := by
  have w := magnified_d (s.g n) (a n) (d n) (β n) (o n) t
  rw [v.wave,k.wave] at w
  exact track_velocity k.unit w

theorem lane_diff (k : Zero θ) (v : s.Sampled d θ) :
    ∀ᶠ n in atTop, Differentiable ℝ (s.lane θ a d β o n).X ∧
      Differentiable ℝ (s.lane θ a d β o n).Y := by
  filter_upwards [v] with n h
  exact ⟨fun t => (lane_d k h t).1.differentiableAt,fun t => (lane_d k h t).2.differentiableAt⟩

theorem offset_limit (v : s.Sampled d θ) (h : Tendsto (s.atFrame a d) atTop (𝓝 z))
    (i : 0<z.1.2) (u : Tendsto β atTop (𝓝 z.2)) (t : ℝ) :
    Tendsto (fun x => s.offset a d β x.1 x.2) (focus t) (𝓝 0) := by
  simpa only [sub_self] using! (seen_limit v h i t).snd_nhds.sub (u.comp tendsto_fst)

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.lane_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.lane_diff
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.offset_limit
