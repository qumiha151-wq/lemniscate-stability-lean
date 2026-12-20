import SolitonClassification.Limits.ClosedAxes

/-! # The observed axis ratio on a whole sequence and its degenerate alternative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

variable {p : ℕ → Profile} {u : ℕ → ℝ} {B : ℝ}
  (h : Tendsto (fun n => (p n).H) atTop atTop)
  (l : ∀ n, (p n).SupportLap (u n)) (j : ∀ n, HalfReturn (p n) (u n))
  (b : ∀ n, u n≤B ∨ |(p n).totalTurn (u n)|≤B)
  (f : ∀ᶠ n in atTop, ¬(p n).TwoRoots)
include h l j b f

theorem observed_axes {δ : ℝ} (d : 0<δ) (v : ∀ᶠ n in atTop, δ≤(p n).minimumStress) :
    Tendsto (fun n => √(p n).minimumStress) atTop (𝓝 target) := by
  have t : Tendsto (fun n => (p n).minimumStress) atTop (𝓝 (target^2)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε i
    obtain ⟨R,g⟩ := long_axes d i B
    filter_upwards [f,v,h.eventually (eventually_ge_atTop R)] with n a c r
    rw [Real.dist_eq]
    exact g _ r a _ ⟨c,l n,b n⟩ (j n)
  simpa only [Real.sqrt_sq target_bounds.1.le] using t.sqrt

theorem axis_or_zero {m : ℝ}
    (w : Tendsto (fun n => (p n).minimumStress) atTop (𝓝 m)) :
    m=0 ∨ m=target^2 := by
  have w0 : 0≤m := by
    apply ge_of_tendsto w
    refine Eventually.of_forall fun n => ?_
    obtain ⟨x,_,k,_⟩ := (p n).least_stress
    rw [← k]
    exact norm_nonneg _
  rcases w0.eq_or_lt with r|r
  · exact .inl r.symm
  have i := observed_axes h l j b f (show 0<m/2 by positivity)
    ((w.eventually_const_lt (half_lt_self r)).mono fun _ x => x.le)
  have v := tendsto_nhds_unique w.sqrt i
  exact .inr (by rw [← v,Real.sq_sqrt w0])

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.observed_axes
#print axioms ClosedSimilarity.Limits.Selected.axis_or_zero
