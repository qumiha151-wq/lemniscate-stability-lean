import SolitonClassification.Limits.JoinEstimates
import SolitonClassification.Limits.Correctors

/-! # Endpoint errors from bounded scalar correctors -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem periodic_scalar {q : ℝ → ℝ} (c : Continuous q) (p : Function.Periodic q cycle) :
    ∃ B : ℝ, 1≤B ∧ ∀ s, |q s|≤B := by
  obtain ⟨b,h⟩ := periodic_bound (Complex.continuous_ofReal.comp c)
    (fun s => congrArg Complex.ofReal (p s))
  exact ⟨max 1 b,le_max_left _ _,fun s => by
    simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using
      (h s).trans (le_max_right 1 b)⟩

theorem derivative_increment {s t A : ℝ} {f : ℝ → ℝ} (h : s≤t)
    (d : ∀ x∈Icc s t, ∃ v : ℝ, HasDerivAt f v x ∧ |v|≤A) :
    increment f s t (A*(t-s)) := by
  have m (x : ℝ) (hx : x∈Icc s t) :
      HasDerivAt f (deriv f x) x ∧ ‖deriv f x‖≤A := by
    obtain ⟨v,j,k⟩ := d x hx
    rw [j.deriv,Real.norm_eq_abs]
    exact ⟨j,k⟩
  have i := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (m x hx).1.hasDerivWithinAt) (fun x hx => (m x hx).2)
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] at i

theorem corrected_increment {s t A : ℝ} {f q J : ℝ → ℝ} (h : s≤t)
    (d : ∀ x∈Icc s t, ∃ v : ℝ, HasDerivAt (fun y => f y-q y) v x ∧ |v|≤A)
    (j : ∀ x∈Icc s t, |q x|≤J x) :
    increment f s t (A*(t-s)+J s+J t) := by
  have k := derivative_increment h d
  simp only [increment,abs_sub_le_iff] at k ⊢
  have i := abs_le.mp (j s (left_mem_Icc.mpr h))
  have e := abs_le.mp (j t (right_mem_Icc.mpr h))
  constructor <;> linarith

def cumulative (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, f s

theorem cumulative_d {f : ℝ → ℝ} (c : Continuous f) (t : ℝ) :
    HasDerivAt (cumulative f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem cumulative_sub {f : ℝ → ℝ} (c : Continuous f) (s t : ℝ) :
    cumulative f t-cumulative f s = ∫ u in s..t, f u :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => cumulative_d c x)
    (c.intervalIntegrable _ _)).symm

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.corrected_increment
#print axioms ClosedSimilarity.Limits.cumulative_sub
