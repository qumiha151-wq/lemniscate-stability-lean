import SolitonClassification.Sheets.ActualOpening

/-! # A nonzero opening for arbitrary moving wave indices, without auxiliary endpoint maps -/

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

theorem signed_separation {s : Series} {d a b o : ℕ → ℝ} {l m : ℕ → ℕ}
    {σ t θ T β : ℝ} {k : ℕ} (p : Sign σ) (i : 0<t) (z : Zero θ)
    (f : s.Sampled d θ) (h : Tendsto (s.atFrame a d) atTop (𝓝 (initialFrame σ t)))
    (y : s.Many l (elapsedAt (2*k) t)) (u : Tendsto o atTop (𝓝 (σ*(k*π))))
    (c : s.Closes l o 2 1) (q : s.Many m T) (j : Tendsto b atTop (𝓝 β)) :
    coefficient θ (modelEnd σ t T β)≠0 ∧
    Opening θ (modelEnd σ t T β) s.H
      (s.atFrame (a+b) (s.phaseShift (s.nextWave d m) span))
      (s.atFrame (a+b+o) (s.nextWave (s.nextWave d m) l)) := by
  obtain ⟨_,_,_,r,v⟩ := return_passage p i y u θ
  obtain ⟨_,_,_,g⟩ := passage_exists p i q j θ
  obtain ⟨_,_,w⟩ := two_windows (z:=initialFrame σ t) z one_pos
  obtain ⟨_,_,e⟩ := two_windows z (end_data i σ T β).1
  exact ⟨model_nonzero z p i _ _,g.actual_opening f h w e r v c⟩

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.signed_separation
