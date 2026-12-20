import SolitonClassification.Sheets.FractionalGap

/-! # All fractional long returns determine their two actual arcs -/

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
    {σ t θ T β : ℝ} {k N r : ℕ}

theorem return_pair (p : Sign σ) (i : 0<t) (z : Zero θ)
    (f : s.Sampled d θ) (h : Tendsto (s.atFrame a d) atTop (𝓝 (initialFrame σ t)))
    (y : s.Many l (elapsedAt (2*k) t)) (u : Tendsto o atTop (𝓝 (σ*(k*π))))
    (n : 0<N) (c : s.Closes l o N r) (q : s.Many m T) (j : Tendsto b atTop (𝓝 β)) :
    s.Pairing θ (a+b) (s.phaseShift (s.nextWave d m) span)
      (a+b+o) (s.nextWave (s.nextWave d m) l) (modelEnd σ t T β) (r/(N:ℝ)) := by
  obtain ⟨_,_,_,R,v⟩ := return_passage p i y u θ
  obtain ⟨_,_,_,g⟩ := passage_exists p i q j θ
  obtain ⟨_,_,w⟩ := two_windows (z:=initialFrame σ t) z one_pos
  have D := (end_data i σ T β).1
  obtain ⟨_,_,e⟩ := two_windows z D
  have x := s.next_launch f m
  have P := R.fraction f h w n v c
  have Q := R.target f h
  have a₁ := g.target (s.next_launch f l) Q
  have a₂ := g.spread f h w e (s.next_launch f l) Q P
  have E : s.nextWave (s.nextWave d l) m=s.nextWave (s.nextWave d m) l := by
    rw [s.advance_add,s.advance_add]
    simp_rw [Nat.add_comm (l _) (m _)]
  rw [E,add_right_comm a o b] at a₁
  simp only [E,add_right_comm a o b] at a₂
  exact pairing_of_fraction z x (s.next_launch x l) D (g.target f h) a₁ a₂

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.return_pair
