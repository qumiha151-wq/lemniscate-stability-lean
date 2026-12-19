import SolitonClassification.Limits.WindowLimits

/-! # Continuity and monotonicity of the predicted half-turn data -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem lower_of_limits {f g : ℕ → ℝ} {x y ε : ℝ}
    (i : 0<ε) (j : x≤y) (h : Tendsto f atTop (𝓝 x)) (k : Tendsto g atTop (𝓝 y)) :
    ∀ᶠ n in atTop, f n-ε<g n := by
  have r := (h.sub k).eventually_lt_const (by linarith : x-y<ε)
  exact r.mono fun n t => by linarith

theorem half_mono {r t : ℝ} (p : 0≤r) (h : r≤t) :
    halfLength r≤halfLength t ∧ halfCount r≤halfCount t ∧ halfBending r≤halfBending t := by
  have j := mul_pos two_pos omega0_pos
  exact ⟨div_le_div_of_nonneg_right (moment_mono p h _) j.le,
    mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_left₀ p h _) _) kappa_pos.le,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (moment_mono p h _) j.le) γ_pos.le⟩

theorem half_cont {p : ℕ → Profile} {r : ℝ}
    (v : Tendsto (fun n => (p n).observedRatio) atTop (𝓝 r)) :
    Tendsto (fun n => halfLength (p n).observedRatio) atTop (𝓝 (halfLength r)) ∧
    Tendsto (fun n => halfCount (p n).observedRatio) atTop (𝓝 (halfCount r)) ∧
    Tendsto (fun n => halfBending (p n).observedRatio) atTop (𝓝 (halfBending r)) := by
  have u := moment_continuity v (fun n => (p n).observed_range)
  exact ⟨(u 1).div_const _,((v.pow 2).const_add 1).mul_const _,
    ((u 3).div_const _).const_mul _⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.half_mono
#print axioms ClosedSimilarity.Limits.half_cont
