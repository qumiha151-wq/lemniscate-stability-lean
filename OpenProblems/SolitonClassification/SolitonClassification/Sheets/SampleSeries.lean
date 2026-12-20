import SolitonClassification.Sheets.TwoWindows

/-! # Uniform realization of the short map at moving base points and angles -/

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
structure Series where
  p : ℕ → Profile
  g : ∀ n, (p n).slow.Chart
  high : Tendsto (fun n => (p n).H) atTop atTop
  limit : Tendsto (fun n => defectOf (p n)) atTop (𝓝 0)
  safe : ∀ᶠ n in atTop, Safe (g n)

namespace Series

variable (s : Series)
def H (n : ℕ) := (s.p n).H
def par (n : ℕ) := defectOf (s.p n)
def atFrame (a d : ℕ → ℝ) (n : ℕ) := frameAt (s.g n) (a n) (d n)
def phaseShift (d : ℕ → ℝ) (r : ℝ) (n : ℕ) := windowTime (s.p n) r+d n
def Sampled (d : ℕ → ℝ) (θ : ℝ) := ∀ᶠ n in atTop, At (s.p n) (d n) θ

theorem launch_change {d : ℕ → ℝ} {θ : ℝ} (v : s.Sampled d θ) (r : ℝ) :
    s.Sampled (s.phaseShift d r) (θ+r) := by
  filter_upwards [v] with n h
  simpa only [rate_time,add_comm r θ] using! h.move (windowTime (s.p n) r)

theorem realize {a d : ℕ → ℝ} {θ r : ℝ} {J : Window} {z : Frame}
    (j : Prepared θ r z J) (v : s.Sampled d θ)
    (u : Tendsto (s.atFrame a d) atTop (𝓝 z)) :
    (fun n => halfMap J s.par s.H n (s.atFrame a d n)) =ᶠ[atTop]
      s.atFrame a (s.phaseShift d r) := by
  have b := LocalStep.eventually j s.high (s.high.inv_tendsto_atTop.prodMk_nhds s.limit) u
  filter_upwards [b,s.safe,v] with n y k h
  exact window_end (s.g n) k h y

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.realize
