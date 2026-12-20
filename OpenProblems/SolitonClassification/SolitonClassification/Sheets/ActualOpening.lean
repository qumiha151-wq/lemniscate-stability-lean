import SolitonClassification.Sheets.ProjectedGap

/-! # The signed longitudinal gap on opposite sheets of a sampled closed profile -/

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

theorem Passage.actual_opening {J K R S : Window} (p : Windows θ z J K)
    (r : Windows θ w R S) {l : ℕ → ℕ} {o : ℕ → ℝ} {Q : ℕ → Frame → Frame}
    {D : Frame →L[ℝ] Frame} {C : Frame → Frame} (u : s.Passage θ l o z z Q D C)
    (j : Unipotent D) (c : s.Closes l o 2 1) :
    Opening θ w s.H
      (s.atFrame (a+b) (s.phaseShift (s.nextWave d m) span))
      (s.atFrame (a+b+o) (s.nextWave (s.nextWave d m) l)) := by
  have y := v.target f h
  have k := (Prepared.half_pulse r.zero r.height r.first s.high s.limit).stays y
  have i := k.congr' (s.realize r.first (s.next_launch f m) y)
  have e := v.target (s.next_launch f l) (u.target f h)
  rw [s.advance_add,add_right_comm a o b] at e
  simp_rw [Nat.add_comm (l _) (m _)] at e
  apply r.opening i _ (v.transported_gap f h p r u j c)
  rwa [s.advance_add]

end Series

theorem Opening.separates {θ : ℝ} {z : Frame} {x y : ℕ → Frame} {c : ℕ → ℝ}
    (k : Opening θ z c x y) (i : coefficient θ z≠0) :
    ∀ᶠ n in atTop, draw (x n)≠draw (y n) := by
  filter_upwards [(k.rotated (a:=fun _ => z.2) tendsto_const_nhds).eventually
    (isOpen_ne.mem_nhds i)] with n h
  intro e
  exact h (by rw [e,sub_self,mul_zero,Complex.zero_re,mul_zero])
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Passage.actual_opening
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Opening.separates
