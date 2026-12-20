import SolitonClassification.Sheets.OppositeSamples

/-! # Move the two sampled trajectories along the same long arc -/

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

variable {J K R S : Window} (p : Windows θ z J K) (r : Windows θ w R S)
    {e u : ℕ → ℝ} (t : s.Sampled e θ) (g : Tendsto (s.atFrame u e) atTop (𝓝 z))
include p r t g

theorem Passage.spread {ρ : ℝ}
    (l : Tendsto (fun n => s.H n • (s.atFrame u e n-s.atFrame a d n))
      atTop (𝓝 (ρ • tangentStep z))) :
    Tendsto (fun n => s.H n • (s.atFrame (u+b) (s.nextWave e m) n-
      s.atFrame (a+b) (s.nextWave d m) n)) atTop (𝓝 (ρ • tangentStep w)) := by
  have k := (v.regular.first g h).apply l
  rw [map_smul,v.velocity f h p r] at k
  apply k.congr'
  filter_upwards [v.follow f h,v.follow t g] with n y x
  rw [x,y]

theorem Passage.spread_second
    (l : Tendsto (fun n => s.H n • (s.atFrame u e n-s.atFrame a d n))
      atTop (𝓝 ((1/2:ℝ) • tangentStep z)))
    (q : Tendsto (fun n => s.H n^2 • pairDiff (s.atFrame a d n)
      (s.atFrame u e n) (s.moveBy J K n (s.atFrame a d n))) atTop
        (𝓝 ((1/4:ℝ) • variationStep z (tangentStep z)))) :
    Tendsto (fun n => s.H n^2 • pairDiff (s.atFrame (a+b) (s.nextWave d m) n)
      (s.atFrame (u+b) (s.nextWave e m) n)
      (s.moveBy R S n (s.atFrame (a+b) (s.nextWave d m) n))) atTop
        (𝓝 ((1/4:ℝ) • variationStep w (tangentStep w))) := by
  have k := transported_offset (p.pulse s.high s.limit) (r.pulse s.high s.limit)
    h g v.regular (v.image h) ((v.commute f h p r 1).and (v.commute f h p r 2)) l q
  apply k.2.congr'
  filter_upwards [v.follow f h,v.follow t g] with n y x
  rw [x,y]
  rfl

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Passage.spread_second
