import SolitonClassification.Sheets.SpreadSamples

/-! # Opposite-wave separation at the endpoint of a second long segment -/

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
    (v : s.Passage θ m b z w G A B) (f : s.Sampled d θ)
    (h : Tendsto (s.atFrame a d) atTop (𝓝 z))

include v f h

theorem Passage.transported_gap {J K R S : Window} (p : Windows θ z J K)
    (r : Windows θ w R S) {l : ℕ → ℕ} {o : ℕ → ℝ} {Q : ℕ → Frame → Frame}
    {D : Frame →L[ℝ] Frame} {C : Frame → Frame} (u : s.Passage θ l o z z Q D C)
    (j : Unipotent D) (c : s.Closes l o 2 1) :
    Tendsto (fun n => s.H n^2 •
      (s.atFrame (a+b) (s.phaseShift (s.nextWave d m) span) n-
        s.atFrame (a+b+o) (s.nextWave (s.nextWave d m) l) n)) atTop
          (𝓝 (localDifference R S w)) := by
  have y := u.fraction f h p (by decide : 0<2) j c
  norm_num at y
  have k := v.spread_second f h p r (s.next_launch f l) (u.target f h) y (u.second f h p j c)
  have x := v.target f h
  have g := r.local_offset s.high s.limit x k
  rw [s.advance_add,show a+o+b=a+b+o from add_right_comm _ _ _] at g
  rw [s.advance_add d m l]
  simp_rw [Nat.add_comm (l _) (m _)] at g
  apply g.congr'
  filter_upwards [s.realize r.first (s.next_launch f m) x] with n a'
  exact congrArg (fun t => s.H n^2 •
    (t-s.atFrame (a+b+o) (s.nextWave d (fun n => m n+l n)) n)) a'

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Passage.transported_gap
