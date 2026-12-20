import SolitonClassification.Counting.NearestTurn

/-! # All coincidences have bounded real phase offsets in a nearest-turn strip -/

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

namespace Counting
open Series

variable {s : Series} {a d o x y : ℕ → ℝ} {m l : ℕ → ℕ}
    {σ t θ T R r α X : ℝ} {k : ℕ}

theorem bounded_offsets (b : s.LaunchAt σ t θ a d) (p : s.Many m T)
    (i : lapTime t≤T)
    (q : Tendsto (elapsedWaves s l) atTop (𝓝 (k*lapTime t)))
    (u : Tendsto o atTop (𝓝 α)) (e : ∀ᶠ n in atTop, spin (o n)=1)
    (g : s.Pairing θ a (s.phaseShift (s.nextWave d m) span)
      (a+o) (s.nextWave (s.nextWave d m) l) (modelEnd σ t T 0) r)
    (h : ∀ᶠ n in atTop, x n∈Icc (-crest) crest) (j : Tendsto x atTop (𝓝 X))
    (z : ∀ᶠ n in atTop, s.meet (s.phaseShift (s.nextWave d m) span)
      (s.nextWave (s.nextWave d m) l) n (x n) (y n))
    (w : Tendsto (clockAt s (fun n => -y n)) atTop (𝓝 R))
    (v : |R|≤lapTime t/2) :
    ∃ C, ∀ᶠ n in atTop, y n∈Icc (-C) C := by
  have L := turn_positive t
  have j₁ : 0<T+k*lapTime t := add_pos_of_pos_of_nonneg (L.trans_le i) (by positivity)
  have S := station b (add_clock s m l p.2 q) j₁
  rw [←s.advance_add] at S
  rw [nearest_turn b p i q h z w v] at w
  exact bound_second g (S.rotate u g.right.state g.right.live)
    (e.mono fun _ p => same_rigid p) j z w

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.bounded_offsets
