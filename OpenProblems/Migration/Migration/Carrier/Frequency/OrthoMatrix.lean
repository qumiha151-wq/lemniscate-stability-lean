import Migration.Carrier.Frequency.CellMatrix

/-! # The mass and row conditions follow from Hilbert space orthonormality -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {X : ι → E} {i : ι} {b : HilbertBasis ℤ ℂ E} {z : ι → ℤ → ℂ}
  {U V : ℤ → ℂ} {ξ : ℝ} {μ : ι → ℝ}

theorem basis_mass (b : HilbertBasis ℤ ℂ E) (x : E) (h : ‖x‖ = 1) :
    UnitMass (fun n => inner ℂ (b n) x) := by
  apply Complex.hasSum_ofReal.mp
  have t := b.hasSum_inner_mul_inner x x
  rw [inner_self_eq_norm_sq_to_K,h] at t
  simp only [RCLike.ofReal_one,one_pow] at t
  rw [Complex.ofReal_one]
  apply t.congr_fun
  intro n
  rw [← inner_conj_symm x (b n), RCLike.conj_mul, Complex.ofReal_pow]
  rfl

theorem basis_row (b : HilbertBasis ℤ ℂ E) (p : Orthonormal ℂ X)
    (n : ℤ) (s : Finset ι) : ∑ i ∈ s, ‖inner ℂ (b n) (X i)‖^2 ≤ 1 := by
  simp_rw [norm_inner_symm (b n)]
  have h := p.sum_inner_products_le (b n) (s := s)
  rwa [b.orthonormal.norm_eq_one n,one_pow] at h

theorem matrix_family (p : Orthonormal ℂ X) (c : ∀ i n, z i n = inner ℂ (b n) (X i))
    (w : Fast U) (y : Fast V) (e : ∀ i, MatrixEq U V ξ (μ i) (z i)) :
    Family (major U V) ξ μ (fun i n => ‖z i n‖) := by
  have m (i) : UnitMass (z i) := by
    rw [show z i = _ from funext (c i)]
    exact basis_mass b (X i) (p.norm_eq_one i)
  refine ⟨fun i => (e i).envelope (major_rapid w y) (m i), m, ?_⟩
  intro n s
  simp_rw [c]
  exact basis_row b p n s

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.basis_mass
#print axioms MigrationGeometry.Carrier.Frequency.basis_row
#print axioms MigrationGeometry.Carrier.Frequency.matrix_family
