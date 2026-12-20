import SolitonClassification.Counting.EllipseBearing

/-! # The closest turn index is forced by equality on the limiting ellipse -/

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

theorem close_angles {x y : ℝ} (l : x≤y+π) (u : y≤x+π)
    (h : sin x=sin y) (k : cos x=cos y) : x=y := by
  have w : cos (x-y)=1 := by
    rw [cos_sub,h,k,←sq,←sq,cos_sq_add_sin_sq]
  obtain ⟨n,e⟩ := (cos_eq_one_iff _).mp w
  rcases lt_trichotomy n 0 with a|rfl|a
  · have j : (n:ℝ)≤ -1 := by exact_mod_cast (show n≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right j pi_pos.le,pi_pos]
  · simp at e
    linarith
  · have j : (1:ℝ)≤n := by exact_mod_cast a
    linarith [mul_le_mul_of_nonneg_right j pi_pos.le,pi_pos]

theorem identify_turn {σ t x y : ℝ} (s : Sign σ) (i : 0<t)
    (e : ovalPosition σ t x=ovalPosition σ t y) (k : ℕ)
    (l : x+k*lapTime t ≤ y+lapTime t/2) (u : y ≤ x+k*lapTime t+lapTime t/2) :
    y=x+k*lapTime t := by
  have m := bearing_strict i
  obtain ⟨a,b⟩ := same_bearing s i e
  apply m.injective
  apply close_angles
  · simpa only [bearing_half i] using m.monotone u
  · simpa only [bearing_half i] using m.monotone l
  · rw [bearing_full i,sin_add_nat_mul_two_pi,a]
  · rw [bearing_full i,cos_add_nat_mul_two_pi,b]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.close_angles
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.identify_turn
