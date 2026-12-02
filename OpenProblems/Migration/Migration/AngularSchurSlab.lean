import Migration.CartesianSlabKernel

/-! A weighted column estimate for a Fourier evolution operator, on arbitrary
finite sets of input and output modes. Both sets may grow independently. -/

open scoped BigOperators
namespace MigrationGeometry.AngularSchurSlab

theorem column_bound {I J : Type*} (s : Finset I) (t : Finset J)
    (a : I → J → ℝ) (e w : J → ℝ) (K : ℝ)
    (he : ∀ j ∈ t, 0 ≤ e j) (hcol : ∀ j ∈ t, ∑ i ∈ s, a i j ≤ K * w j) :
    ∑ i ∈ s, ∑ j ∈ t, a i j * e j ≤ K * ∑ j ∈ t, w j * e j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcol j hj) (he j hj)

theorem spatial_weights {l n : ℝ} (hl : 0 < l) (hn : 0 ≤ n) :
    l * n ≤ max 1 (l^4*n^4) ∧ l^2*n^2 ≤ max 1 (l^4*n^4) := by
  have hx : 0 ≤ l*n := mul_nonneg hl.le hn
  rw [← mul_pow, ← mul_pow]
  by_cases h : l*n ≤ 1
  · have hb : (l*n)^2 ≤ 1 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
    exact ⟨h.trans (le_max_left ..), hb.trans (le_max_left ..)⟩
  · have h1 : 1 ≤ l*n := le_of_not_ge h
    have h2 : l*n ≤ (l*n)^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr h1)]
    have h3 : 1 ≤ (l*n)^2 := h1.trans h2
    have h4 : (l*n)^2 ≤ (l*n)^4 := by
      nlinarith [mul_nonneg (sq_nonneg (l*n)) (sub_nonneg.mpr h3)]
    exact ⟨(h2.trans h4).trans (le_max_right ..), h4.trans (le_max_right ..)⟩

#print axioms column_bound
#print axioms spatial_weights
end MigrationGeometry.AngularSchurSlab
