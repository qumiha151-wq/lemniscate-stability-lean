import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SolitonClassification.Ray.StoppedMiranda

/-! # Support trajectories based on a reflection axis -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

/-- The pure expander support equations with a lifted tangent angle, in arclength. -/
structure Shot where
  k : ℝ → ℝ
  v : ℝ → ℝ
  F : ℝ → ℝ
  G : ℝ → ℝ
  θ : ℝ → ℝ
  dk : ∀ s, HasDerivAt k (v s) s
  dv : ∀ s, HasDerivAt v (F s - k s ^ 3 / 2) s
  dF : ∀ s, HasDerivAt F (k s * G s) s
  dG : ∀ s, HasDerivAt G (1 - k s * F s) s
  turn : ∀ s, HasDerivAt θ (k s) s
  v0 : v 0 = 0
  G0 : G 0 = 0
  θ0 : θ 0 = 0

/-- Compare values using pointwise derivatives. Singleton intervals are allowed. -/
theorem falls {a b : ℝ} {f : ℝ → ℝ} (ab : a ≤ b)
    (d : ∀ s ∈ Icc a b, ∃ e, HasDerivAt f e s ∧ e ≤ 0) : f b ≤ f a := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (f := f) _ _ _ (left_mem_Icc.mpr ab)
    (right_mem_Icc.mpr ab) ab
  · intro x hx
    obtain ⟨e,p,_⟩ := d x hx
    exact p.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨e,p,_⟩ := d x (interior_subset hx)
    exact p.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨e,p,h⟩ := d x (interior_subset hx)
    rw [p.deriv]
    exact h

theorem rises {a b : ℝ} {f : ℝ → ℝ} (ab : a ≤ b)
    (d : ∀ s ∈ Icc a b, ∃ e, HasDerivAt f e s ∧ 0 ≤ e) : f a ≤ f b := by
  apply neg_le_neg_iff.mp
  apply falls (f := fun s => -f s) ab
  intro s hs
  obtain ⟨e,p,h⟩ := d s hs
  exact ⟨_,p.neg,neg_nonpos.mpr h⟩

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.falls
#print axioms ClosedSimilarity.Limits.Ray.rises
