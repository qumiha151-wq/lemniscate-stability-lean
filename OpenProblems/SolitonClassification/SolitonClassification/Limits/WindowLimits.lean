import SolitonClassification.Limits.TruncateWindow

/-! # The half-window captures both counts, absolute turning and bending -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem half_limits {s t : ℝ} (h : HalfArc Y W s t)
    {u : ℕ → ℝ} (b : ∀ n, (p n).SupportLap (u n)) (j : ∀ n, ¬(p n).TwoRoots) :
    let d := fun n => min t (s+u n)
    Tendsto (fun n => d n-s) atTop (𝓝 (halfLength (ratio Y))) ∧
    ArcLimits p (fun _ => s) d (halfCount (ratio Y)) ∧
    Tendsto (fun n => (p n).arcBending s (d n)/(p n).A^3) atTop
      (𝓝 (halfBending (ratio Y))) := by
  have w := a.cut_limit h b j
  have i : ∀ᶠ n in atTop, s≤min t (s+u n) := Eventually.of_forall fun n =>
    le_min h.inc.le (le_add_of_nonneg_right (b n).positive.le)
  refine ⟨?_,?_,?_⟩
  · rw [←h.extent];exact w.sub_const s
  · rw [←h.counting];exact a.measured tendsto_const_nhds w i
  rw [←h.bending];exact a.bending_limit tendsto_const_nhds w i

theorem least_ratio {r : ℝ} (v : Tendsto (fun n => (p n).observedRatio) atTop (𝓝 r)) :
    r≤ratio Y := by
  obtain ⟨_,_,_,x,m⟩ := (Profile.full_trace a).contains_half
  have j : 0≤ratio Y := div_nonneg (norm_nonneg _) D_pos.le
  have b := (a.value x).norm.sqrt
  rw [m,Real.sqrt_sq j] at b
  apply le_of_tendsto_of_tendsto v b
  refine Eventually.of_forall fun n => ?_
  obtain ⟨_,_,_,g⟩ := (p n).least_stress
  exact Real.sqrt_le_sqrt (g x)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.half_limits
#print axioms ClosedSimilarity.Limits.Convergence.least_ratio
