import Migration.FactorSquare

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def convCoeff (s t : Finset ℤ) (q r : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ k ∈ s, if n-k ∈ t then q k * r (n-k) else 0

def diagCoeff (s t : Finset ℤ) (q r : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ k ∈ s, if k-n ∈ t then q k * star (r (k-n)) else 0

/-- Group an arbitrary finite bilinear expansion by a prescribed output
frequency. The inverse selects the second input for each first input.
Unused output frequencies have coefficient zero. -/
theorem frequency_groups (s t u : Finset ℤ) (index back : ℤ → ℤ → ℤ)
    (coeff : ℤ → ℤ → ℂ) (v : ℤ → ℂ)
    (inv : ∀ k l n, index k l = n ↔ l = back k n)
    (closed : ∀ k ∈ s, ∀ l ∈ t, index k l ∈ u) :
    (∑ k ∈ s, ∑ l ∈ t, coeff k l * v (index k l)) =
      ∑ n ∈ u, (∑ k ∈ s, if back k n ∈ t then coeff k (back k n) else 0) * v n := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := u)]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    _ = ∑ l ∈ t, ∑ n ∈ u, if index k l = n then coeff k l * v n else 0 := by
      apply Finset.sum_congr rfl
      intro l hl
      simp [closed k hk l hl]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      simp only [inv k,Finset.sum_ite_eq']
      split <;> simp

/-- Multiplication of two finite Fourier sums on any containing output set. -/
theorem factor_mul (s t u : Finset ℤ) (q r : ℤ → ℂ)
    (closed : ∀ k ∈ s, ∀ l ∈ t, k+l ∈ u) (x : ℝ) :
    factor s q x * factor t r x = factor u (convCoeff s t q r) x := by
  have eq := frequency_groups s t u (fun k l => k+l) (fun k n => n-k)
    (fun k l => q k * r l) (fun n => Field.wave n x) (by intros; omega) closed
  refine Eq.trans ?_ eq
  unfold factor
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  change q k * Field.wave k x * (r l * Field.wave l x) = _
  rw [Field.wave_add]
  ring

/-- Correlation groups terms on the diagonals of the product table. -/
theorem factor_mul_star (s t u : Finset ℤ) (q r : ℤ → ℂ)
    (closed : ∀ k ∈ s, ∀ l ∈ t, k-l ∈ u) (x : ℝ) :
    factor s q x * star (factor t r x) = factor u (diagCoeff s t q r) x := by
  have eq := frequency_groups s t u (fun k l => k-l) (fun k n => k-n)
    (fun k l => q k * star (r l)) (fun n => direction ((n:ℝ)*x)) (by intros; omega) closed
  refine (factor_mul_star_sum s t q r x).trans (Eq.trans ?_ eq)
  simp only [Int.cast_sub]

theorem factorSquare_diag (s u : Finset ℤ) (q : ℤ → ℂ)
    (closed : ∀ k ∈ s, ∀ l ∈ s, k-l ∈ u) (x : ℝ) :
    factorSquare s q x = (factor u (diagCoeff s s q q) x).re := by
  rw [← factor_mul_star s s u q q closed x,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rfl

theorem factorSquare_diag_deriv (s u : Finset ℤ) (q : ℤ → ℂ)
    (closed : ∀ k ∈ s, ∀ l ∈ s, k-l ∈ u) (x : ℝ) :
    HasDerivAt (factorSquare s q)
      (∑ n ∈ u, ((n:ℂ) * Complex.I * diagCoeff s s q q n * direction ((n:ℝ)*x)).re) x := by
  rw [show factorSquare s q = _ from funext (factorSquare_diag s u q closed)]
  have e := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (factor_deriv u (diagCoeff s s q q) x)
  apply e.congr_deriv
  exact Complex.re_sum ..

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.frequency_groups
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_mul
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_mul_star
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factorSquare_diag
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factorSquare_diag_deriv
