import Migration.Carrier.Frequency.ReverseEntry

/-! # Reverse absolute sums from Bessel alone, with no ordering of eigenvalues -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ι : Type*} {K : ℤ → ℝ} {ξ : ℝ} {μ : ι → ℝ} {u : ι → ℤ → ℝ}

structure Family (K : ℤ → ℝ) (ξ : ℝ) (μ : ι → ℝ) (u : ι → ℤ → ℝ) : Prop where
  env : ∀ i, Envelope K ξ (μ i) (u i)
  unit : ∀ i, HasSum (fun n => (u i n)^2) 1
  bessel : ∀ m, ∀ s : Finset ι, ∑ i ∈ s, (u i m)^2 ≤ 1

variable (a : Family K ξ μ u) (d : Rapid K) (h : |ξ| ≤ 1)
include a d h

theorem Family.pair_bound (k : ℕ) (s : Finset ι) (m n : ℤ) :
    ∑ i ∈ s, eig (μ i)^k*u i m*(u i n)^2 ≤
      (factor K k * wt m ^ k * 2)*tail m n := by
  apply (Finset.sum_le_sum (fun i _ => (a.env i).reverse_entry d h k m n)).trans
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib]
  have j := d.factor_pos k
  have b := wt_pos m
  have y := tail_nn m n
  have l := a.bessel m s
  have z := a.bessel n s
  gcongr
  linarith

theorem Family.row_finite (k : ℕ) (m : ℤ) (s : Finset ι) :
    ∑ i ∈ s, eig (μ i)^k*u i m ≤ (factor K k * wt m ^ k * 2) * budget := by
  have y (i : ι) (_ : i ∈ s) :
      HasSum (fun n => eig (μ i)^k*u i m*(u i n)^2) (eig (μ i)^k*u i m) := by
    simpa only [mul_one] using (a.unit i).mul_left (eig (μ i)^k*u i m)
  obtain ⟨v,w⟩ := tail_total m
  have j := d.factor_pos k
  have b := wt_pos m
  exact (hasSum_le (a.pair_bound d h k s m) (hasSum_sum y)
    (v.hasSum.mul_left _)).trans (mul_le_mul_of_nonneg_left w (by positivity))

theorem Family.row (k : ℕ) (m : ℤ) :
    Summable (fun i => eig (μ i)^k*u i m) ∧
      (∑' i, eig (μ i)^k*u i m) ≤ (factor K k * wt m ^ k * 2) * budget := by
  have p : (0 : ι → ℝ) ≤ fun i => eig (μ i)^k*u i m :=
    fun i => mul_nonneg (pow_nonneg (eig_pos _).le k) ((a.env i).nn m)
  exact ⟨summable_of_sum_le p (a.row_finite d h k m),
    Real.tsum_le_of_sum_le p (a.row_finite d h k m)⟩

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Family.pair_bound
#print axioms MigrationGeometry.Carrier.Frequency.Family.row_finite
#print axioms MigrationGeometry.Carrier.Frequency.Family.row
