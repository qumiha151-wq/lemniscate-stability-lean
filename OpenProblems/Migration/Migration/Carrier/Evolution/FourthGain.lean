import Migration.Carrier.Evolution.TimeEstimates

/-! # Upgrade eigenvalue gain to four full powers of the spectral weight -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}

def cost4 (d δ : ℝ) := 1 + 8 * (1+δ)/(d*δ)

theorem cost4_one {δ : ℝ} (h : 0 < d) (p : 0 < δ) : 1 ≤ cost4 d δ :=
  le_add_of_nonneg_right (by positivity)

theorem spectral_fourth {δ : ℝ} (h : 0 < d) (p : 0 < δ) (v : δ ≤ |ν|) :
    eig ν ^ 4 ≤ cost4 d δ * (d*|ν|) := by
  have a := fourth_add_one (radius ν)
  rw [radius_pow] at a
  apply a.trans
  rw [cost4,add_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left v h.le]

theorem gain_fourth_le {δ N x C : ℝ} (h : 0 < d) (p : 0 < δ)
    (v : δ ≤ |ν|) (u : 0 ≤ x) (g : d*|ν| * x ≤ C * N) :
    eig ν ^ 4 * x ≤ (cost4 d δ * C) * N := by
  apply (mul_le_mul_of_nonneg_right (spectral_fourth h p v) u).trans
  rw [mul_assoc,mul_assoc (cost4 d δ) C]
  exact mul_le_mul_of_nonneg_left g (zero_le_one.trans (cost4_one h p))

theorem TimeEstimates.fourth {δ C : ℝ} {y : ℝ → ℂ}
    (e : TimeEstimates d ν a b C f y)
    (h : 0 < d) (p : 0 < δ) (v : δ ≤ |ν|) (l : a ≤ b) :
    eig ν ^ 4 * timeMass a b y ≤ (cost4 d δ*C) * timeMass a b f ∧
    ∀ H, (∀ s ∈ Icc a b, ‖f s‖ ≤ H) → ∀ t ∈ Icc a b,
      eig ν ^ 4 * ‖y t‖ ≤ (cost4 d δ*C) * H :=
  ⟨gain_fourth_le h p v (timeMass_nn l y) e.integral,
    fun H r t ht => gain_fourth_le h p v (norm_nonneg _) (e.uniform H r t ht)⟩

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.spectral_fourth
#print axioms MigrationGeometry.Carrier.Evolution.TimeEstimates.fourth
