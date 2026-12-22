import Migration.Carrier.Evolution.SpectralGain

/-! # The spectral action costs four powers of the fast weight -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 45000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ δ : ℝ} {c : ℝ × ℝ → ℝ} {j k : ℕ} {M : ℤ → ℝ}
  {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : I → ℝ} {x : ℤ → I → E}

def action (μ : I → ℝ) (x : ℤ → I → E) (n : ℤ) (i : I) := (μ i : ℂ) • x n i

theorem eig_abs (ν : ℝ) : |ν| ≤ eig ν ^ 4 := by
  apply (radius_pow ν).symm.le.trans
  exact pow_le_pow_left₀ (radius_nn _) (le_add_of_nonneg_left zero_le_one) _

theorem spectral_action {y : I → E} (s : OrderSum (eig ∘ μ) (j+4) y) :
    OrderSum (eig ∘ μ) j (fun i => (μ i : ℂ) • y i) ∧
      orderNorm (eig ∘ μ) j (fun i => (μ i : ℂ) • y i) ≤ orderNorm (eig ∘ μ) (j+4) y := by
  have l (i) : eig (μ i) ^ j * ‖(μ i : ℂ) • y i‖ ≤ eig (μ i) ^ (j+4) * ‖y i‖ := by
    rw [pow_add,norm_smul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (eig_abs _) (pow_pos (eig_pos _) _).le) (norm_nonneg _)
  have r := s.of_nonneg_of_le (fun i =>
    mul_nonneg (pow_pos (eig_pos _) _).le (norm_nonneg _)) l
  exact ⟨r,r.tsum_le_tsum l s⟩

theorem Mixed.act (s : Mixed wt k (eig ∘ μ) (j+4) x) :
    Mixed wt k (eig ∘ μ) j (action μ x) ∧
    mixedNorm wt k (eig ∘ μ) j (action μ x) ≤ mixedNorm wt k (eig ∘ μ) (j+4) x := by
  simpa only [one_mul] using s.bound (w := eig ∘ μ) (y := action μ x) (C := 1) (fun i => (wt_pos i).le)
    (fun i => (eig_pos (μ i)).le) (fun _ r => ⟨(spectral_action r).1,by rw [one_mul]; exact (spectral_action r).2⟩)

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Mixed.act
#print axioms MigrationGeometry.Carrier.Evolution.spectral_action
