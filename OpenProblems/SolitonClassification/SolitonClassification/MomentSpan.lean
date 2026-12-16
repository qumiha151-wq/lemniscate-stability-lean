import SolitonClassification.MomentBounds

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {f g : ℝ → ℝ}

/-- One scalar estimate controls all rational Taylor tests at once. -/
def SampleBounds (f g : ℝ → ℝ) (K : ℝ) : Prop :=
  (∀ t, |f t| ≤ K) ∧ (∀ s t, |f t-f s| ≤ K*|t-s|) ∧
    ∀ s t, |f t-f s-(t-s)*g s| ≤ K*(t-s)^2

theorem sample_bounds (p : Function.Periodic f 1)
    (d : ∀ t, HasDerivAt f (g t) t) (h : ContDiff ℝ 1 g) :
    ∀ᶠ K : ℝ in atTop, SampleBounds f g K := by
  have pg := periodic_rate p d
  have e (t : ℝ) : HasDerivAt g (deriv g t) t :=
    (h.differentiable (by simp) t).hasDerivAt
  have c : Continuous f := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  obtain ⟨A,ha⟩ := bounded_period c p
  obtain ⟨B,hb⟩ := bounded_period h.continuous pg
  obtain ⟨D,hd⟩ := bounded_period (h.continuous_deriv le_rfl) (periodic_rate pg e)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B,eventually_ge_atTop D,
    eventually_ge_atTop (0:ℝ)] with K a b m pos
  exact ⟨fun t => (ha t).trans a, diff_control d (fun t => (hb t).trans b),
    quadratic_control d pos (diff_control e (fun t => (hd t).trans m))⟩

theorem rational_cap {P : ℝ → Prop} (e : ∀ᶠ K : ℝ in atTop, P K) :
    ∃ r : ℚ, 0<r ∧ P r := by
  obtain ⟨k,h⟩ := eventually_atTop.1 (e.and (eventually_gt_atTop (0:ℝ)))
  obtain ⟨n,hn⟩ := exists_nat_gt k
  have x := h n hn.le
  refine ⟨n,?_,?_⟩
  · exact_mod_cast x.2
  · simpa only [Rat.cast_natCast] using x.1

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.sample_bounds
#print axioms ClosedSimilarity.ShapeMoments.rational_cap
