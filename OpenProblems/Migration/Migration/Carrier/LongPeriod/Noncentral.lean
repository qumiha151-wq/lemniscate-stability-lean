import Migration.Carrier.LongPeriod.ResiduePair

/-! # One uniform inverse-period bound for every noncentral residue, without grouping or cutoffs -/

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

theorem noncentral {ρ : ℝ} (v : 0 < ρ) (j : ℕ) :
    ∃ L Q H : ℝ, 0 ≤ L ∧ 0 ≤ Q ∧ 0 ≤ H ∧
    ∀ {N r : ℤ}, 0 < N → |waveNo N r| ≤ 1 → ρ ≤ ‖Frequency.phase (waveNo N r) - 1‖ →
      ∀ D : JacobiBasis (waveNo N r), ∀ {a b σ}, ∀ g : Clock A B a b σ,
        Pair h g D j L Q H := by
  obtain ⟨C,c,w⟩ := rate_moment h j
  obtain ⟨L,H,e,t,f⟩ := Frozen.inverse_for_basis h v (j+4) j
  refine ⟨_,_,_,mul_nonneg (by positivity : (0:ℝ) ≤ 2^(j+4)) e,
    mul_nonneg (factor_nn c j) e,mul_nonneg (by positivity : (0:ℝ) ≤ 2^j) t,?_⟩
  intro N r p u o D a b σ g
  exact paired h g D p u (v.trans_le o) (w g) (f u (Or.inl o) D g)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.noncentral
