import Migration.Carrier.Evolution.SpectralTrace

/-! # Mixed estimates for the full spectral family in both time norms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ δ : ℝ} {c : ℝ × ℝ → ℝ} {j k : ℕ} {M : ℤ → ℝ}
  {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : I → ℝ} {x : ℤ → I → E}
namespace Rate
variable {h : Rate c A B d} {g : Clock A B a b σ} (S : Scale a b E)
  {w : I → ℝ}
variable [CompleteSpace E]

theorem Family.speed (l : Family h g μ k M)
    (q : ∀ i, 0 < w i) (s : Mixed wt k w j x) :
    Mixed wt k w j (h.speed g S μ x) ∧
    mixedNorm wt k w j (h.speed g S μ x) ≤
      (1 + d⁻¹ * mom M k) * mixedNorm wt k w j x :=
  s.column_bound wt_pos q (fun i r => (l.bounds i).velocity S r)

theorem Family.gain (l : Family h g μ k M)
    (p : 0 < δ) (v : ∀ i, δ ≤ |μ i| ∨ Function.swap x i = 0)
    (s : Mixed wt k (eig ∘ μ) j x) :
    Mixed wt k (eig ∘ μ) (j+4) (h.amplitude g S μ x) ∧
    mixedNorm wt k (eig ∘ μ) (j+4) (h.amplitude g S μ x) ≤
      cost4 d δ * mom M k * mixedNorm wt k (eig ∘ μ) j x :=
  s.columns wt_pos (fun i => eig_pos (μ i)) (fun i r => (l.bounds i).active S p (v i) r)

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.Family.speed
#print axioms MigrationGeometry.Carrier.Evolution.Rate.Family.gain
