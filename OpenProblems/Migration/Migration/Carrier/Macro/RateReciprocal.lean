import Migration.Carrier.Macro.RateDerivative

/-! # Construct the reciprocal weight from the existing positive-rate hypothesis -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b M T L d t : ℝ} {c : ℝ × ℝ → ℝ}

theorem reciprocal_exists (h : Rate c a b d) (m : 0 ≤ M) :
    ∃ T L, Nonempty (Reciprocal a b M T L (Function.curry c)) := by
  obtain ⟨K,p,r⟩ := timeRate_bound h
  let U := fun z => max d (c z)
  have y : Continuous U := continuous_const.max h.smooth.continuous
  have q (z) : 0 < U z := h.pos.trans_le (le_max_left ..)
  have j (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) : d < c (t,x) :=
    (show d < 2*d by linarith only [h.pos]).trans_le (h.lower t (Ioo_subset_Icc_self ht) x)
  have e (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) : U (t,x) = c (t,x) :=
    max_eq_right (j t ht x).le
  refine ⟨K/d,d⁻¹*M,⟨⟨fun t x => (U (t,x))⁻¹,fun t x => -timeRate c (t,x)/U (t,x)^2,
    y.inv₀ (fun z => (q z).ne'),(by
      change Continuous (fun z => - timeRate c z / U z ^ 2)
      exact Continuous.div (f:=fun z => -timeRate c z) (g:=fun z => U z ^ 2)
        (timeRate_cont h).neg (y.pow 2) (fun z => pow_ne_zero _ (q z).ne')),?_,fun t _ x => inv_pos.mpr (q _),?_,?_,?_,
    m,div_nonneg p h.pos.le,mul_nonneg (inv_pos.mpr h.pos).le m⟩⟩⟩
  · intro t ht x
    rw [e t ht x]
    refine ((timeRate_d h t x).inv (h.pos.trans (j t ht x)).ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    exact congrArg Inv.inv (e z hz x)
  · intro t ht x
    rw [e t ht x]
    exact inv_mul_cancel₀ (h.pos.trans (j t ht x)).ne'
  · intro t ht x
    have v := (le_abs_self _).trans (r t (Ioo_subset_Icc_self ht) x)
    have w : d ≤ U (t,x) := le_max_left ..
    have i := q (t,x)
    have o := h.pos
    field_simp
    linarith only [mul_le_mul_of_nonneg_right v o.le, mul_le_mul_of_nonneg_left w p]
  · intro t ht x
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h.pos (show d ≤ U (t,x) from le_max_left ..)) m

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.reciprocal_exists
