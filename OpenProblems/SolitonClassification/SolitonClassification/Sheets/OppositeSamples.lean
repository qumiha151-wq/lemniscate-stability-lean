import SolitonClassification.Sheets.ExcessWaves

/-! # Second-order comparison of the exceptional opposite samples on the real trajectory -/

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

variable {s : Series} {m : ℕ → ℕ} {a b d : ℕ → ℝ} {θ : ℝ}
    {z w : Frame} {G : ℕ → Frame → Frame} {A : Frame →L[ℝ] Frame} {B : Frame → Frame}
    (v : s.Passage θ m b z z G A B) (f : s.Sampled d θ)
    (h : Tendsto (s.atFrame a d) atTop (𝓝 z))

    {J K : Window} (p : Windows θ z J K)
include v f h p

theorem Passage.opposite_step (u : s.Closes m b 2 1) :
    ∀ᶠ n in atTop, HalfStep (G n) (s.moveBy J K n) (s.atFrame a d n) := by
  filter_upwards [v.excess f h p u,v.commute f h p p 1,v.commute f h p p 2] with n i j l
  exact ⟨i,j,l⟩

theorem Passage.second (k : Unipotent A) (u : s.Closes m b 2 1) :
    Tendsto (fun n => s.H n^2 • pairDiff (s.atFrame a d n)
      (s.atFrame (a+b) (s.nextWave d m) n) (s.moveBy J K n (s.atFrame a d n))) atTop
        (𝓝 ((1/4:ℝ) • variationStep z (tangentStep z))) := by
  apply (half_acceleration (p.pulse s.high s.limit) h v.regular k
    (v.image h) (v.opposite_step f h p u)).congr'
  filter_upwards [v.follow f h] with n j
  rw [j]
  rfl

theorem Passage.gap (k : Unipotent A) (u : s.Closes m b 2 1) :
    Tendsto (fun n => s.H n^2 • (s.atFrame a (s.phaseShift d span) n-
      s.atFrame (a+b) (s.nextWave d m) n)) atTop (𝓝 (localDifference J K z)) := by
  apply (p.local_offset s.high s.limit h (v.second f h p k u)).congr'
  filter_upwards [s.realize p.first f h] with n j
  exact congrArg (fun t => s.H n^2 • (t-s.atFrame (a+b) (s.nextWave d m) n)) j

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Passage.gap
