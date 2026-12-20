import SolitonClassification.Sheets.OpeningMatch

/-! # The local crossing theorem at the opposite return, with freely moving indices -/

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

variable {s : Series} {d a b o : ℕ → ℝ} {l m : ℕ → ℕ}
    {σ t θ T β : ℝ} {k : ℕ}

theorem opposite_isolated (p : Sign σ) (i : 0<t) (z : Zero θ)
    (f : s.Sampled d θ) (h : Tendsto (s.atFrame a d) atTop (𝓝 (initialFrame σ t)))
    (y : s.Many l (elapsedAt (2*k) t)) (u : Tendsto o atTop (𝓝 (σ*(k*π))))
    (c : s.Closes l o 2 1) (q : s.Many m T) (j : Tendsto b atTop (𝓝 β)) :
    s.Isolated θ (a+b) (s.phaseShift (s.nextWave d m) span)
      (a+b+o) (s.nextWave (s.nextWave d m) l) 0 := by
  obtain ⟨_,_,_,r,v⟩ := return_passage p i y u θ
  obtain ⟨_,_,_,g⟩ := passage_exists p i q j θ
  obtain ⟨_,_,w⟩ := two_windows (z:=initialFrame σ t) z one_pos
  have D := (end_data i σ T β).1
  obtain ⟨_,_,e⟩ := two_windows z D
  have x := s.next_launch f m
  have P := short_stays x (g.target f h) D span
  have Q := g.target (s.next_launch f l) (r.target f h)
  rw [s.advance_add,add_right_comm a o b] at Q
  simp_rw [Nat.add_comm (l _) (m _)] at Q
  apply resolve_opposite z (s.launch_change x span) (s.next_launch x l) D
    (model_nonzero z p i _ _) P _ (g.actual_opening f h w e r v c) (g.transported_gap f h w e r v c)
  rwa [s.advance_add]

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.opposite_isolated
