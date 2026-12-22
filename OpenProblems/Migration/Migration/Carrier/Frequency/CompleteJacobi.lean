import Migration.Carrier.Frequency.CellBasis

/-! # Uniform weighted bounds and spectral gaps on an actual complete smooth Jacobi eigenbasis -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

abbrev JacobiBasis (ξ : ℝ) := CellBasis jacU jacV ξ

theorem jacobi_basis {ξ : ℝ} (h : |ξ| ≤ 1) : Nonempty (JacobiBasis ξ) :=
  cell_basis jacU_smooth jacV_smooth jacU_real jacV_real h

theorem complete_jacobi (ρ : ℝ) (r : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, |ξ| ≤ 1 → ∃ B : JacobiBasis ξ,
      (∀ i, Separated ρ ξ (B.μ i) → δ ≤ |B.μ i|) ∧
      (∀ i, ∃ V W : Jet, Jet.value V W = B.F i ∧ Quasi (phase ξ) (Jet.value V W) ∧
        ∀ x, Jet.image V W x = B.μ i * Jet.value V W x) ∧
      (∀ k : ℕ,
        Transfer (fun i => eig (B.μ i)^k) (fun n => wt n ^ k) (cellArray ξ B.F)
          (cellCost jacU jacV k) ∧
        Transfer (fun n => wt n ^ k) (fun i => eig (B.μ i)^k)
          (fun n i => cellArray ξ B.F i n) (2*cellCost jacU jacV k)) := by
  obtain ⟨δ,p,d⟩ := jacobi_gap ρ r
  refine ⟨δ,p,fun ξ h => ?_⟩
  obtain ⟨B⟩ := jacobi_basis h
  exact ⟨B,fun i => d (B.eigen i) (B.nonzero i),
    fun i => (B.eigen i).jets,B.system.estimates h⟩

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.jacobi_basis
#print axioms MigrationGeometry.Carrier.Frequency.complete_jacobi
