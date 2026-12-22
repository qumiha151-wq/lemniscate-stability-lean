import Migration.Carrier.LongPeriod.ApproxAssembly

/-! # A single choice of bases and solution for all high residues -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
variable {η L Q H : ℝ}

abbrev Bases (N : ℤ) (η : ℝ) := ∀ i : Band N η, JacobiBasis (waveNo N i)

def bases (N : ℤ) (η : ℝ) : Bases N η :=
  fun i => Classical.choice (jacobi_basis (band i).1.small)

variable (D : Bases N η)

def answer (R : Scale a b E) (f : ℤ → E) :=
  ∑ i : Band N η, field h g (D i) R (slice f i)

def rateAnswer (R : Scale a b E) (f : ℤ → E) :=
  ∑ i : Band N η, speed h g (D i) R (slice f i)

omit [NormedSpace ℂ E] in
theorem high_again (f : ℤ → E) :
    high N η (high N η f) = high N η f := by
  funext q
  unfold high
  split <;> rfl

omit [NormedSpace ℂ E] in
theorem high_bound {f : ℤ → E} (s : OrderSum (weight N) j f) (η : ℝ) :
    OrderSum (weight N) j (high N η f) ∧
      orderNorm (weight N) j (high N η f) ≤ orderNorm (weight N) j f := by
  have v (q) : weight N q ^ j * ‖high N η f q‖ ≤ weight N q ^ j * ‖f q‖ := by
    apply mul_le_mul_of_nonneg_left _ (pow_pos (weight_pos _ _) _).le
    unfold high
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  have t := s.of_nonneg_of_le (fun i =>
    mul_nonneg (pow_pos (weight_pos _ _) _).le (norm_nonneg _)) v
  exact ⟨t,t.tsum_le_tsum v s⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.high_again
#print axioms MigrationGeometry.Carrier.LongPeriod.high_bound
#print axioms MigrationGeometry.Carrier.LongPeriod.bases
