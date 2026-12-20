import SolitonClassification.Sheets.SampleSeries

/-! # The composite half steps equal a full wave, including after a moving base change -/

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
variable (s : Series)

def nextWave (d : ℕ → ℝ) (m : ℕ → ℕ) (n : ℕ) := Cycles.duration (s.p n) (m n)+d n
def moveBy (J K : Window) := combined J K s.par s.H

theorem next_launch {θ : ℝ} {d : ℕ → ℝ} (u : s.Sampled d θ) (m : ℕ → ℕ) :
    s.Sampled (s.nextWave d m) θ :=
  u.mono fun n h => h.shift (m n)

theorem join_half (d : ℕ → ℝ) :
    s.phaseShift (s.phaseShift d span) span=s.nextWave d (fun _ => 1) := by
  ext n
  rw [phaseShift,phaseShift,nextWave,Cycles.duration,Nat.cast_one,one_mul,
    ←window_step,span,windowTime,windowTime]
  ring

variable {θ : ℝ} {z : Frame} {J K : Window}
    (w : Windows θ z J K) {a d : ℕ → ℝ}
    (v : s.Sampled d θ) (u : Tendsto (s.atFrame a d) atTop (𝓝 z))

include w v u

theorem full_sample :
    (fun n => s.moveBy J K n (s.atFrame a d n)) =ᶠ[atTop]
      s.atFrame a (s.nextWave d (fun _ => 1)) := by
  have b := s.realize w.first v u
  have l := (Prepared.half_pulse w.zero w.height w.first s.high s.limit).stays u
  have f := s.realize w.second (s.launch_change v span) (l.congr' b)
  rw [s.join_half] at f
  apply EventuallyEq.trans _ f
  filter_upwards [b] with n k
  exact congrArg (halfMap K s.par s.H n) k

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.full_sample
