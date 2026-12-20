import SolitonClassification.Reflection.MeasuredLaps

/-! # Counting the number of primitive laps from the second order departure -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Axes

def departure (M N : ℕ → ℕ) (j : ℕ) := (j:ℝ)^2*(2*(M j:ℝ)/N j-1)

theorem gap_formula {m n : ℕ} (i : 0<n) (v : n=2*m+1 ∨ 2*m=n+1) :
    |2*(m:ℝ)/n-1|=1/(n:ℝ) := by
  have p : (0:ℝ)<n := by exact_mod_cast i
  rw [div_sub_one p.ne',abs_div,abs_of_pos p]
  rcases v with l|l
  · have w : (n:ℝ)=2*m+1 := by exact_mod_cast l
    rw [show 2*(m:ℝ)-n= -1 by linarith,abs_neg,abs_one]
  have w : 2*(m:ℝ)=n+1 := by exact_mod_cast l
  rw [show 2*(m:ℝ)-n=1 by linarith,abs_one]

theorem spacing {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile}
    (s : Laps a P M N X) (d : Tendsto (shift P) atTop (𝓝 (angle a)))
    (o : ∀ᶠ j in atTop, N j=2*M j+1 ∨ 2*M j=N j+1) :
    Tendsto (departure M N) atTop (𝓝 (angle a)) ∧
      Tendsto (fun j : ℕ => (j:ℝ)^2/N j) atTop (𝓝 |angle a|) := by
  have k : Tendsto (departure M N) atTop (𝓝 (angle a)) := d.congr' s.actual
  refine ⟨k,k.abs.congr' ?_⟩
  filter_upwards [s.rational,o] with j h v
  change |departure M N j|=_
  rw [departure,abs_mul,abs_of_nonneg (sq_nonneg _),gap_formula h.2.1 v,mul_one_div]

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.spacing
