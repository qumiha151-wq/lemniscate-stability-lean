import Migration.Carrier.LongPeriod.HighPair

/-! # All noncentral physical inputs, with no auxiliary phase width or spatial cutoff -/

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

theorem high_inverse (v : 0 < η) (j : ℕ) :
    ∃ L Q H : ℝ, 0 ≤ L ∧ 0 ≤ Q ∧ 0 ≤ H ∧
    ∀ {N : ℤ}, 0 < N → ∀ {a b σ}, ∀ g : Clock A B a b σ,
      HighPair h g (bases N η) j L Q H := by
  obtain ⟨ρ,p,r⟩ := band_gap v
  obtain ⟨L,Q,H,l,m,u,t⟩ := noncentral h p j
  have d : (0:ℝ) ≤ 2^j := by positivity
  refine ⟨_,_,_,mul_nonneg l d,mul_nonneg m d,mul_nonneg u d,?_⟩
  intro N n a b σ g
  exact high_pair h g _ n l m u
    (fun i => t n (band i).1.small (r i) (bases N η i) g)

omit [NormedSpace ℂ E] in
theorem high_identity {f : ℤ → E}
    (s : ∀ q, |waveNo N (residueNo N q)| < η → f q = 0) : high N η f = f := by
  funext q
  unfold high
  split
  · rfl
  exact (s q (lt_of_not_ge ‹_›)).symm

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.high_inverse
#print axioms MigrationGeometry.Carrier.LongPeriod.high_identity
