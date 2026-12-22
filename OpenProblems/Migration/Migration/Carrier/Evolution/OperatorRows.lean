import Migration.Carrier.Evolution.OperatorSeries

/-! # Absolutely convergent convolution of the rate and the time solution operators -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}
namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ)

def row (ν : ℝ) (n m : ℤ) : Data a b →L[ℂ] Paths a b :=
  (ContinuousLinearMap.mul ℂ (Paths a b) (h.multiplier g m)).comp (h.entry g ν (n-m))

theorem row_apply (ν : ℝ) (n m : ℤ) (f : Data a b) :
    h.row g ν n m f = h.multiplier g m * h.entry g ν (n-m) f := rfl

theorem row_series (ν : ℝ) (n : ℤ) :
    ∃ R : Data a b →L[ℂ] Paths a b, ∀ f,
      HasSum (fun m => h.multiplier g m * h.entry g ν (n-m) f) (R f) := by
  obtain ⟨M,p,u⟩ := h.common 0
  let H := ∑' i, M i
  have w : 0 ≤ H := tsum_nonneg p.nn
  apply operator_series (h.row g ν n)
    (fun i => mul_nonneg (norm_nonneg _) w) ((h.multiplier_sum g).mul_right H)
  intro m x
  rw [row_apply,mul_assoc]
  apply (norm_mul_le ..).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have k : M (n-m) ≤ H := p.total.le_tsum _ fun l _ => p.nn l
  exact ((u g ν (n-m)).1.point x).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))
end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.row_series
