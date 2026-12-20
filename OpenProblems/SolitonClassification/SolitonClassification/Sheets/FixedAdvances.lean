import SolitonClassification.Sheets.AdvanceSeries

/-! # Read any fixed number of successive waves to first order -/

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
variable (s : Series) {θ : ℝ} {z : Frame} {J K : Window}
    (w : Windows θ z J K) {a d : ℕ → ℝ}
    (v : s.Sampled d θ) (u : Tendsto (s.atFrame a d) atTop (𝓝 z))

theorem advance_add (d : ℕ → ℝ) (r m : ℕ → ℕ) :
    s.nextWave (s.nextWave d r) m=s.nextWave d (fun n => r n+m n) := by
  ext n
  simp only [nextWave,Cycles.duration,Nat.cast_add]
  ring

include w v u

theorem iterate_eq (k : ℕ) :
    (fun n => (s.moveBy J K n)^[k] (s.atFrame a d n)) =ᶠ[atTop]
      s.atFrame a (s.nextWave d (fun _ => k)) := by
  induction k with
  | zero =>
    have k : s.nextWave d (fun _ => 0)=d := by ext;simp [nextWave,Cycles.duration]
    simp [k]
  | succ k ih =>
    have i := (w.pulse s.high s.limit).iterated u k
    have b := s.full_sample w (s.next_launch v (fun _ => k)) (i.1.congr' ih)
    rw [s.advance_add] at b
    filter_upwards [b,ih] with n h j
    rw [Function.iterate_succ_apply',j]
    exact h

theorem first_order (k : ℕ) :
    Tendsto (s.atFrame a (s.nextWave d (fun _ => k))) atTop (𝓝 z) ∧
    Tendsto (fun n => s.H n • (s.atFrame a (s.nextWave d (fun _ => k)) n-s.atFrame a d n))
      atTop (𝓝 ((k:ℝ) • tangentStep z)) := by
  have h := (w.pulse s.high s.limit).iterated u k
  have b := s.iterate_eq w v u k
  refine ⟨h.1.congr' b,h.2.congr' ?_⟩
  filter_upwards [b] with n j
  exact congrArg (fun x => s.H n • (x-s.atFrame a d n)) j

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.first_order
