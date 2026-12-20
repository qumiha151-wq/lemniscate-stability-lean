import SolitonClassification.Limits.CircularCoefficient

/-! # A common formulation for both orientations of a return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def scaledError (p : Profile) (u : ℝ) (k : ℕ) :=
  p.H^2*(|p.totalTurn u|/(k*π)-1)

variable {p : ℕ → Profile} {u : ℕ → ℝ} {a t : ℝ} {k : ℕ}

theorem oriented_law (b : 1≤k) (e : |a|=k*π)
    (j : Tendsto (fun n => (p n).totalTurn (u n)) atTop (𝓝 a))
    (v : Tendsto (fun n => ((p n).marker (u n)).im) atTop (𝓝 (coefficient t*(2*a)))) :
    Tendsto (fun n => scaledError (p n) (u n) k) atTop (𝓝 (coefficient t)) := by
  have m : 0<(k:ℝ) := by exact_mod_cast (show 0<k from b)
  have h : a≠0 := abs_pos.mp (e.trans_gt (by positivity))
  have f : spin (2*a)=1 := by
    rw [spin_integral]
    rcases lt_or_gt_of_ne h with c|c
    · rw [abs_of_neg c] at e
      exact ⟨-(k:ℤ),by push_cast;linarith only [e]⟩
    rw [abs_of_pos c] at e
    exact ⟨k,by push_cast;rw [e];ring⟩
  apply (read_angle h f j v).congr'
  have r := (j.div_const a)
  rw [div_self h] at r
  filter_upwards [r.eventually_const_lt zero_lt_one] with n z
  rw [scaledError,←e,←abs_div,abs_of_pos z];rfl

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.oriented_law
