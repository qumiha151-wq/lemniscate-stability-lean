import Migration.Carrier.Frequency.TwoTransforms

/-! # Uniform bounds and the spectral gap for the actual Jacobi system in either time norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {ξ : ℝ} {μ : ι → ℝ} {F : ι → ℝ → ℂ} {u v : ℝ → ℂ}

abbrev JacobiSystem (ξ : ℝ) (μ : ι → ℝ) (F : ι → ℝ → ℂ) :=
  CellOrtho jacU jacV ξ μ F

theorem jet_system {V W : ι → Jet}
    (q : ∀ i, Quasi (phase ξ) (Jet.value (V i) (W i)))
    (e : ∀ i x, Jet.image (V i) (W i) x = μ i * Jet.value (V i) (W i) x)
    (o : Orthonormal ℂ (fun i => (jet_eigen (q i) (e i)).vec)) :
    JacobiSystem ξ μ (fun i => Jet.value (V i) (W i)) :=
  ⟨jacU_smooth,jacV_smooth,fun i => jet_eigen (q i) (e i),o⟩

theorem jacobi_system_estimates (k : ℕ) (ρ : ℝ) (r : 0 < ρ) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ {ξ : ℝ} {μ : ι → ℝ} {F : ι → ℝ → ℂ},
      JacobiSystem ξ μ F → |ξ| ≤ 1 →
      (∀ i, Separated ρ ξ (μ i) → δ ≤ |μ i|) ∧
      (∀ x : ι → E, OrderSum (eig ∘ μ) k x →
        OrderSum wt k (synth ξ F x) ∧
        orderNorm wt k (synth ξ F x) ≤ C * orderNorm (eig ∘ μ) k x) ∧
      (∀ y : ℤ → E, OrderSum wt k y →
        OrderSum (eig ∘ μ) k (analyze ξ F y) ∧
        orderNorm (eig ∘ μ) k (analyze ξ F y) ≤ 2*C * orderNorm wt k y) := by
  obtain ⟨δ,p,d⟩ := jacobi_gap ρ r
  refine ⟨δ,cellCost jacU jacV k,p,?_⟩
  intro ξ μ F a h
  exact ⟨fun i => d (a.eigen i) ((a.eigen i).nonzero (a.ortho.norm_eq_one i)),
    fun _ s => (a.synthesis h s).2,fun _ s => (a.analysis h s).2⟩

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.jet_system
#print axioms MigrationGeometry.Carrier.Frequency.jacobi_system_estimates
