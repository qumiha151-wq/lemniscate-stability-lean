import SolitonClassification.Sheets.RepeatedLaps

/-! # The same closed segment iterated D times leaves exactly r excess waves -/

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

theorem Passage.excess {D r : ℕ} (u : s.Closes m b D r) :
    ∀ᶠ n in atTop, (G n)^[D] (s.atFrame a d n)=(s.moveBy J K n)^[r] (s.atFrame a d n) :=
  (((v.repeat_eq f h D).1.trans (u.remove a d)).trans (s.iterate_eq p f h r).symm)

theorem Passage.fraction {D r : ℕ} (i : 0<D) (k : Unipotent A) (u : s.Closes m b D r) :
    Tendsto (fun n => s.H n • (s.atFrame (a+b) (s.nextWave d m) n-s.atFrame a d n))
      atTop (𝓝 ((r/(D:ℝ)) • tangentStep z)) := by
  let x (n j : ℕ) := (G n)^[j] (s.atFrame a d n)
  have c (j) : Tendsto (fun n => x n j) atTop (𝓝 z) :=
    (v.repeat_eq f h j).2.congr' (v.repeat_eq f h j).1.symm
  have e (j) : ∀ᶠ n in atTop, G n (x n j)=x n (j+1) :=
    Eventually.of_forall fun _ => (Function.iterate_succ_apply' _ _ _).symm
  have y : Tendsto (fun n => s.H n • (x n D-x n 0)) atTop (𝓝 ((r:ℝ) • tangentStep z)) := by
    apply ((p.pulse s.high s.limit).iterated h r).2.congr'
    filter_upwards [v.excess f h p u] with n j
    exact congrArg (fun y => s.H n • (y-s.atFrame a d n)) j.symm
  apply (fractional k i v.regular.first c e (v.velocity f h p p) y).congr'
  filter_upwards [v.follow f h] with n j
  exact congrArg (fun y => s.H n • (y-s.atFrame a d n)) j

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Passage.fraction
