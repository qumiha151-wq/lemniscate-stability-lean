import Migration.Carrier.LongPeriod.HighCompatibility

/-! # Linearity in physical input coordinates -/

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
variable (D : Bases N η) [CompleteSpace E] {f : ℤ → E}

def HighLinear (R : Scale a b E) (j : ℕ) :=
  ∀ {u v : ℤ → E}, OrderSum (weight N) j u → OrderSum (weight N) j v → ∀ z : ℂ,
    answer h g D R (z • u + v) = z • answer h g D R u + answer h g D R v ∧
    rateAnswer h g D R (z • u + v) = z • rateAnswer h g D R u + rateAnswer h g D R v

theorem high_linear (R : Scale a b E) (p : 0 < N) (j : ℕ) : HighLinear h g D R j := by
  intro u v s t z
  have l (i : Band N η) := residue_linear h g (D i) R (band i).1.small j
    ((slice_norm p η s).1 i) ((slice_norm p η t).1 i) z
  constructor
  · unfold answer
    rw [Finset.smul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (l i).1)
  unfold rateAnswer
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => (l i).2)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.high_linear
