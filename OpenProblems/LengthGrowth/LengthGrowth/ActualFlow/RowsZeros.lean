import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Order.Interval.Set.Infinite

/-! Localization of the exceptional parameters of a scalar analytic function
and selection of an arbitrarily small shift avoiding them. -/

open Set Filter

namespace LengthGrowth.RotatingFront.Rows

/-- A zero-free exterior region leaves only finitely many zeros on a
narrower closed half-plane. -/
theorem finite_zeros {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | -(1/4) < z.re}) {r : ℝ} (hr : 0 ≤ r)
    (hne : ∀ z : ℂ, -(1/4) < z.re → r ≤ ‖z‖ → f z ≠ 0) :
    Set.Finite {z : ℂ | -(1/8) ≤ z.re ∧ f z = 0} := by
  have hgap : -(1/4 : ℝ) < -(1/8) := by norm_num
  have hr' : -(1/4 : ℝ) < (r : ℂ).re := by
    rw [Complex.ofReal_re]
    exact lt_of_lt_of_le (by norm_num) hr
  have hn : f r ≠ 0 := hne r hr' (by simp [Complex.norm_real, abs_of_nonneg hr])
  have hd := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_halfSpace_re_gt _).isPreconnected).resolve_left fun h => hn (h hr')
  let K := Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | -(1/8) ≤ z.re}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hs : K ⊆ {z : ℂ | -(1/4) < z.re} := fun _ hz => hgap.trans_le hz.2
  have hd' : {z : ℂ | f z ≠ 0} ∈ codiscreteWithin K := codiscreteWithin_mono hs hd
  apply (hc.finite_sdiff_of_mem_codiscreteWithin hd').subset
  rintro z ⟨hz, he⟩
  have hz' : ‖z‖ < r := lt_of_not_ge fun h => hne z (hgap.trans_le hz) h he
  exact ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hz'.le, hz⟩,
    fun h => h he⟩

/-- Choose a vertical line strictly to the left of the imaginary axis. -/
theorem avoid {s : Set ℂ} (hs : s.Finite) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ ∀ z ∈ s, z.re ≠ -η := by
  have h : 0 < min ε (1/8) := lt_min he (by norm_num)
  obtain ⟨η, hη, hn⟩ := (Ioo_infinite h).exists_notMem_finite
    (hs.image fun z => -z.re)
  obtain ⟨hε, hη'⟩ := lt_min_iff.mp hη.2
  refine ⟨η, hη.1, hε, hη', fun z hz heq => hn ⟨z, hz, ?_⟩⟩
  exact neg_eq_iff_eq_neg.mpr heq

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.finite_zeros
#print axioms LengthGrowth.RotatingFront.Rows.avoid

